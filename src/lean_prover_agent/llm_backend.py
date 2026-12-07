import json
import math
import os
import re
import shutil
import subprocess
from abc import ABC, abstractmethod
from collections.abc import Callable
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Lock
from time import perf_counter, sleep
from typing import Literal

import httpx
from google import genai
from google.genai import errors, types
from google.genai.client import DebugConfig

from .models import LLMResponse


class LLMBackendError(RuntimeError):
    """The requested model did not produce a usable response."""


class QuotaExhaustedError(LLMBackendError):
    """The provider has blocked further requests because of quota or rate limits."""

    def __init__(self, model: str, returncode: int):
        self.model = model
        self.returncode = returncode
        super().__init__(f"Codex quota or rate limit reached for {model} (exit {returncode})")


_CODEX_QUOTA = re.compile(
    r"\b(?:402|429)\b|rate[ _-]?limit|too many requests|resource_exhausted|"
    r"usage[ _-]limit|insufficient[ _-]quota|quota (?:is |has been )?(?:exhausted|exceeded)|"
    r"(?:hit|reached) (?:your|the) (?:current )?limit|billing[ _](?:disabled|required|not_enabled)",
    re.I,
)
_CODEX_PROOF_INSTRUCTIONS = (
    "Return only the requested Lean proof text, without Markdown fences or explanations. "
    "Do not use tools or create, edit, or delete any files.\n\n"
)


class LLMBackend(ABC):
    model: str

    @property
    def cache_identity(self) -> str:
        return f"{type(self).__name__}:{self.model}"

    @abstractmethod
    def generate(self, prompt: str, *, seed: int) -> LLMResponse:
        raise NotImplementedError


class MockLLMBackend(LLMBackend):
    def __init__(self, respond: Callable[[str, int], str | LLMResponse], model: str = "mock"):
        self.respond = respond
        self.model = model

    def generate(self, prompt: str, *, seed: int) -> LLMResponse:
        started = perf_counter()
        reply = self.respond(prompt, seed)
        if isinstance(reply, LLMResponse):
            return reply
        return LLMResponse(text=reply, model=self.model, elapsed_seconds=perf_counter() - started)


class CodexCLIBackend(LLMBackend):
    def __init__(self, model: str | None = None, reasoning_effort: str | None = None,
                 *, command: str = "codex", timeout_seconds: float = 180):
        self.model = model or "codex-default"
        self.requested_model = model
        self.reasoning_effort = reasoning_effort
        self.command = command
        self.timeout_seconds = timeout_seconds

    @property
    def cache_identity(self) -> str:
        return f"{type(self).__name__}:v2:{json.dumps([self.requested_model, self.reasoning_effort])}"

    def _launcher(self) -> list[str]:
        names = [self.command]
        if os.name == "nt" and not Path(self.command).suffix:
            names = [f"{self.command}.exe", f"{self.command}.cmd", self.command]
        resolved = next((path for name in names if (path := shutil.which(name))), None)
        if resolved is None:
            raise LLMBackendError(f"Could not locate the Codex executable: {self.command}")
        executable = Path(resolved).resolve()
        if os.name == "nt" and executable.suffix.lower() in {"", ".cmd", ".bat", ".ps1"}:
            # Launch the npm entry point directly, without cmd.exe or PowerShell.
            npm_script = executable.parent / "node_modules" / "@openai" / "codex" / "bin" / "codex.js"
            bundled_node = executable.parent / "node.exe"
            node = str(bundled_node) if bundled_node.is_file() else shutil.which("node.exe")
            if not npm_script.is_file() or node is None:
                raise LLMBackendError("Use the native Codex executable or install Codex and Node via npm")
            return [str(Path(node).resolve()), str(npm_script)]
        return [str(executable)]

    def generate(self, prompt: str, *, seed: int) -> LLMResponse:
        # Codex exec does not expose a sampling seed. The runner still keys caches by seed.
        started = perf_counter()
        with TemporaryDirectory(prefix="lean-agent-codex-") as directory:
            final_message = Path(directory) / "reply.txt"
            args = self._launcher() + [
                "-c", 'approval_policy="never"', "exec", "--ephemeral", "--skip-git-repo-check",
                "--sandbox", "read-only", "--json", "--output-last-message", str(final_message),
            ]
            if self.requested_model:
                args += ["--model", self.requested_model]
            if self.reasoning_effort:
                args += ["-c", f"model_reasoning_effort={json.dumps(self.reasoning_effort)}"]
            try:
                payload = _CODEX_PROOF_INSTRUCTIONS + prompt
                result = subprocess.run(
                    args + ["-"], cwd=directory, input=payload.replace("\r\n", "\n").replace("\r", "\n").encode("utf-8"),
                    capture_output=True, timeout=self.timeout_seconds,
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                raise LLMBackendError(f"codex exec could not complete: {exc}") from exc
            usage = {}
            errors = []
            turn_failed = False
            for line in result.stdout.decode("utf-8", errors="replace").splitlines():
                try:
                    event = json.loads(line)
                except json.JSONDecodeError:
                    continue
                if not isinstance(event, dict):
                    continue
                if event.get("type") == "turn.completed" and isinstance(event.get("usage"), dict):
                    usage = event["usage"]
                elif event.get("type") in {"turn.failed", "error"}:
                    turn_failed |= event["type"] == "turn.failed"
                    errors.append(json.dumps(event, ensure_ascii=False))

            if result.returncode or turn_failed or not final_message.is_file():
                detail = "\n".join([result.stderr.decode("utf-8", errors="replace"), *errors]).strip()
                if _CODEX_QUOTA.search(detail):
                    raise QuotaExhaustedError(self.model, result.returncode)
                detail = detail[-3000:] or "no final message"
                raise LLMBackendError(f"codex exec exited with {result.returncode}: {detail}")
            reply = final_message.read_text(encoding="utf-8").strip()
        if not reply:
            raise LLMBackendError("codex exec returned an empty final message")

        def count(field: str) -> int | None:
            value = usage.get(field)
            return value if type(value) is int and value >= 0 else None

        input_tokens = count("input_tokens")
        output_tokens = count("output_tokens")
        return LLMResponse(
            text=reply, model=self.model, elapsed_seconds=perf_counter() - started,
            prompt_tokens=input_tokens, completion_tokens=output_tokens,
            cached_input_tokens=count("cached_input_tokens"),
            total_tokens=input_tokens + output_tokens if input_tokens is not None and output_tokens is not None else None,
        )


class OpenAICompatibleBackend(LLMBackend):
    def __init__(self, model: str, base_url: str, *, api_key_env: str = "OPENAI_API_KEY",
                 timeout_seconds: float = 180):
        self.model = model
        url = httpx.URL(base_url)
        if url.scheme not in {"http", "https"} or not url.host or url.userinfo or url.query or url.fragment:
            raise ValueError("Use an HTTP(S) API base URL without credentials, query, or fragment")
        self.base_url = str(url).rstrip("/")
        self.api_key_env = api_key_env
        self.timeout_seconds = timeout_seconds

    @property
    def cache_identity(self) -> str:
        return f"{super().cache_identity}:{self.base_url}"

    def generate(self, prompt: str, *, seed: int) -> LLMResponse:
        key = os.environ.get(self.api_key_env)
        if not key:
            raise LLMBackendError(f"Set {self.api_key_env} to use the configured API endpoint")
        started = perf_counter()
        try:
            response = httpx.post(
                f"{self.base_url}/chat/completions",
                headers={"Authorization": f"Bearer {key}"},
                json={"model": self.model, "messages": [{"role": "user", "content": prompt}], "seed": seed},
                timeout=self.timeout_seconds,
            )
            response.raise_for_status()
            data = response.json()
            reply = data["choices"][0]["message"]["content"]
            if not isinstance(reply, str) or not reply.strip():
                raise ValueError("empty choice content")
        except httpx.HTTPStatusError as exc:
            raise LLMBackendError(f"API request failed with HTTP {exc.response.status_code}") from exc
        except (httpx.RequestError, ValueError, KeyError, IndexError, TypeError) as exc:
            raise LLMBackendError(f"API request failed: {type(exc).__name__}") from exc
        usage = data.get("usage") or {}
        return LLMResponse(text=reply, model=data.get("model") or self.model,
                           elapsed_seconds=perf_counter() - started,
                           prompt_tokens=usage.get("prompt_tokens"),
                           completion_tokens=usage.get("completion_tokens"),
                           total_tokens=usage.get("total_tokens"))


GeminiMode = Literal["auto", "ai_studio", "vertex_express"]
_GEMINI_STATUSES = {"INVALID_ARGUMENT", "UNAUTHENTICATED", "PERMISSION_DENIED", "NOT_FOUND",
                    "FAILED_PRECONDITION", "RESOURCE_EXHAUSTED", "UNAVAILABLE", "INTERNAL"}
_GEMINI_REASONS = {"API_KEY_INVALID", "API_KEY_SERVICE_BLOCKED", "API_KEY_EXPIRED",
                   "BILLING_DISABLED", "BILLING_NOT_ENABLED", "BILLING_REQUIRED"}
_KEY_FORMAT_ERROR = re.compile(r"(?:api|auth(?:orization)?) key (?:format|prefix).{0,30}"
                               r"(?:not supported|invalid|unrecognized)|"
                               r"(?:unsupported|invalid|unrecognized) (?:api|auth(?:orization)?) key format", re.I)


class GeminiAPIBackend(LLMBackend):
    def __init__(self, model: str, *, api_mode: GeminiMode = "auto", api_key: str | None = None,
                 rpm: float = 12, max_retries: int = 3, timeout_seconds: float = 180,
                 max_output_tokens: int | None = None):
        if api_mode not in {"auto", "ai_studio", "vertex_express"}:
            raise ValueError("Unknown Gemini API mode")
        if not math.isfinite(rpm) or rpm <= 0 or max_retries < 0:
            raise ValueError("Gemini RPM must be finite and positive, and retries nonnegative")
        if max_output_tokens is not None and max_output_tokens <= 0:
            raise ValueError("Gemini output token limit must be positive")
        self.model = model
        self.api_mode = api_mode
        self.active_mode = "ai_studio" if api_mode == "auto" else api_mode
        self._key = api_key or os.environ.get("GEMINI_API_KEY")
        if not self._key:
            raise LLMBackendError("Set GEMINI_API_KEY in the environment or project .env")
        self._interval = 60 / rpm
        self._max_retries = max_retries
        self._timeout_ms = math.ceil(timeout_seconds * 1000)
        self._max_output_tokens = max_output_tokens
        self._lock = Lock()
        self._next_request = 0.0
        self._client = self._make_client(self.active_mode)

    @property
    def cache_identity(self) -> str:
        return f"{super().cache_identity}:{self.api_mode}:{self._max_output_tokens or 'default'}"

    def _make_client(self, mode: str) -> genai.Client:
        try:
            return genai.Client(
                api_key=self._key, vertexai=mode == "vertex_express",
                debug_config=DebugConfig(client_mode=None, replays_directory=None, replay_id=None),
                http_options=types.HttpOptions(
                    base_url=("https://aiplatform.googleapis.com" if mode == "vertex_express"
                              else "https://generativelanguage.googleapis.com"),
                    timeout=self._timeout_ms, retry_options=types.HttpRetryOptions(attempts=1),
                    client_args={"trust_env": False},
                ),
            )
        except Exception:
            raise LLMBackendError(f"Gemini client initialization failed ({mode})") from None

    def generate(self, prompt: str, *, seed: int) -> LLMResponse:
        started = perf_counter()
        config = types.GenerateContentConfig(seed=seed, max_output_tokens=self._max_output_tokens)
        with self._lock:
            response = self._request(prompt, config)
        try:
            reply = response.text
            if not reply or not reply.strip() or self._key in reply:
                raise ValueError("unusable text")
            usage = response.usage_metadata
            return LLMResponse(
                text=reply, model=self.model, elapsed_seconds=perf_counter() - started,
                prompt_tokens=usage.prompt_token_count if usage else None,
                completion_tokens=usage.candidates_token_count if usage else None,
                thinking_tokens=usage.thoughts_token_count if usage else None,
                total_tokens=usage.total_token_count if usage else None,
            )
        except Exception:
            raise LLMBackendError("Gemini returned an unusable response") from None

    def _request(self, prompt: str, config: types.GenerateContentConfig) -> types.GenerateContentResponse:
        retries = 0
        while True:
            delay = self._next_request - perf_counter()
            if delay > 0:
                sleep(delay)
            self._next_request = perf_counter() + self._interval
            try:
                return self._client.models.generate_content(model=self.model, contents=prompt, config=config)
            except errors.APIError as exc:
                code = exc.code if type(exc.code) is int else None
                status = exc.status if exc.status in _GEMINI_STATUSES else None
                if (self.api_mode == "auto" and self.active_mode == "ai_studio" and
                        code in {400, 401, 403} and _KEY_FORMAT_ERROR.search(exc.message or "")):
                    self._client = self._make_client("vertex_express")
                    self.active_mode = "vertex_express"
                    continue
                reason, quota_exhausted = _gemini_error_details(exc)
                if (code not in {400, 401, 402, 403} and (code == 429 or status == "RESOURCE_EXHAUSTED")
                        and not quota_exhausted
                        and reason not in {"BILLING_DISABLED", "BILLING_NOT_ENABLED", "BILLING_REQUIRED"}
                        and retries < self._max_retries):
                    self._next_request = max(self._next_request, perf_counter() + min(60, 5 * 2 ** min(retries, 4)))
                    retries += 1
                    continue
                detail = " ".join(filter(None, [f"HTTP {code}" if code else None, status, reason,
                                                 "quota exhausted" if quota_exhausted else None]))
                raise LLMBackendError(f"Gemini request failed ({self.active_mode}): {detail or 'API error'}") from None
            except Exception:
                raise LLMBackendError(f"Gemini request failed ({self.active_mode}): transport or SDK error") from None


def _gemini_error_details(exc: errors.APIError) -> tuple[str | None, bool]:
    details = exc.details or []
    if isinstance(details, dict):
        details = details.get("error", {}).get("details", [])
    reason = None
    exhausted = False
    for detail in details:
        if detail.get("reason") in _GEMINI_REASONS:
            reason = detail["reason"]
        for violation in detail.get("violations", []):
            quota_id = str(violation.get("quotaId", "")).lower()
            exhausted |= "perday" in quota_id or str(violation.get("quotaValue")) == "0"
    return reason, exhausted
