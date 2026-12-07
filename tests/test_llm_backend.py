import json
from pathlib import Path
from types import SimpleNamespace

import httpx
import pytest
from google.genai import errors, types

from lean_prover_agent.cli import main
from lean_prover_agent.llm_backend import (
    CodexCLIBackend, GeminiAPIBackend, LLMBackendError, OpenAICompatibleBackend, QuotaExhaustedError,
)


def test_codex_reads_final_message(monkeypatch):
    prompt = 'theorem foo : ∀ n : ℕ, n ≤ n ∧ n ∣ n := by\r\n  -- "quoted"\r\n  sorry'

    def invoke(args, **kwargs):
        assert args[:4] == ["codex", "-c", 'approval_policy="never"', "exec"]
        assert args[args.index("--model") + 1] == "explicit-model"
        assert 'model_reasoning_effort="medium"' in args
        stdin = kwargs["input"].decode("utf-8")
        assert stdin.endswith(prompt.replace("\r\n", "\n"))
        assert "without Markdown fences" in stdin and "Do not use tools" in stdin
        assert "text" not in kwargs and "encoding" not in kwargs
        assert all(flag in args for flag in ("--ephemeral", "--skip-git-repo-check", "--json"))
        assert args[args.index("--sandbox") + 1] == "read-only"
        assert args[-1] == "-"
        output = Path(args[args.index("--output-last-message") + 1])
        assert output.parent == Path(kwargs["cwd"])
        output.write_text("trivial\n", encoding="utf-8")
        events = [
            {"type": "error", "message": "retrying after HTTP 429"},
            {"type": "item.completed", "item": {"type": "agent_message", "text": "trivial"}},
            {"type": "turn.completed", "usage": {
                "input_tokens": 71, "cached_input_tokens": 64, "output_tokens": 10,
            }},
        ]
        stdout = "non-JSON log\n" + "\n".join(map(json.dumps, events))
        return SimpleNamespace(returncode=0, stdout=stdout.encode(), stderr=b"")

    monkeypatch.setattr(CodexCLIBackend, "_launcher", lambda self: ["codex"])
    monkeypatch.setattr("lean_prover_agent.llm_backend.subprocess.run", invoke)
    result = CodexCLIBackend("explicit-model", "medium").generate(prompt, seed=11)
    assert result.text == "trivial"
    assert result.model == "explicit-model"
    assert result.elapsed_seconds >= 0
    assert (result.prompt_tokens, result.cached_input_tokens, result.completion_tokens, result.total_tokens) == (
        71, 64, 10, 81,
    )


@pytest.mark.parametrize(("returncode", "stdout", "stderr"), [
    (0, b'{"type":"turn.failed","error":{"message":"You\'ve hit your usage limit"}}', b""),
    (1, b"", b"Unexpected status 429 Too Many Requests"),
    (1, b'{"type":"error","message":"insufficient_quota"}', b""),
])
def test_codex_quota_is_structured(monkeypatch, returncode, stdout, stderr):
    def invoke(args, **kwargs):
        return SimpleNamespace(returncode=returncode, stdout=stdout, stderr=stderr)

    monkeypatch.setattr(CodexCLIBackend, "_launcher", lambda self: ["codex"])
    monkeypatch.setattr("lean_prover_agent.llm_backend.subprocess.run", invoke)
    with pytest.raises(QuotaExhaustedError) as error:
        CodexCLIBackend("fixture").generate("prove True", seed=0)
    assert error.value.model == "fixture"
    assert error.value.returncode == returncode


def test_codex_windows_npm_launcher_uses_absolute_paths(monkeypatch, tmp_path):
    npm = tmp_path / "npm with spaces"
    script = npm / "node_modules" / "@openai" / "codex" / "bin" / "codex.js"
    script.parent.mkdir(parents=True)
    script.touch()
    node = tmp_path / "Node with spaces" / "node.exe"
    shim = npm / "codex.cmd"
    paths = {"codex.cmd": str(shim), "node.exe": str(node)}
    monkeypatch.setattr("lean_prover_agent.llm_backend.os", SimpleNamespace(name="nt"))
    monkeypatch.setattr("lean_prover_agent.llm_backend.shutil.which", paths.get)
    assert CodexCLIBackend()._launcher() == [str(node), str(script)]
    assert CodexCLIBackend(command="codex.cmd")._launcher() == [str(node), str(script)]


def test_openai_compatible_reads_environment_key(monkeypatch):
    backend = OpenAICompatibleBackend("explicit-model", "https://example.invalid/v1/", api_key_env="TEST_LLM_KEY")
    monkeypatch.delenv("TEST_LLM_KEY", raising=False)
    with pytest.raises(LLMBackendError, match="TEST_LLM_KEY"):
        backend.generate("prove True", seed=0)

    def post(url, *, headers, json, timeout):
        assert url == "https://example.invalid/v1/chat/completions"
        assert headers["Authorization"] == "Bearer test-value"
        assert json["seed"] == 17
        assert json["messages"] == [{"role": "user", "content": "prove True"}]
        return httpx.Response(
            200,
            json={"model": "served-model", "choices": [{"message": {"content": "trivial"}}]},
            request=httpx.Request("POST", url),
        )

    monkeypatch.setenv("TEST_LLM_KEY", "test-value")
    monkeypatch.setattr("lean_prover_agent.llm_backend.httpx.post", post)
    result = backend.generate("prove True", seed=17)
    assert result.text == "trivial"
    assert result.model == "served-model"


@pytest.fixture
def gemini(monkeypatch):
    calls, waits, clients, replies = [], [], [], []
    now = 0.0

    def sleep(seconds):
        nonlocal now
        waits.append(seconds)
        now += seconds

    def generate_content(**kwargs):
        calls.append((now, kwargs))
        reply = replies.pop(0)
        if isinstance(reply, Exception):
            raise reply
        return reply

    def client(**kwargs):
        clients.append(kwargs)
        return SimpleNamespace(models=SimpleNamespace(generate_content=generate_content))

    monkeypatch.setenv("GEMINI_API_KEY", "dummy-credential")
    prefix = "lean_prover_agent.llm_backend."
    monkeypatch.setattr(prefix + "genai.Client", client)
    monkeypatch.setattr(prefix + "perf_counter", lambda: now)
    monkeypatch.setattr(prefix + "sleep", sleep)
    return SimpleNamespace(calls=calls, waits=waits, clients=clients, replies=replies)


def _gemini_reply():
    return SimpleNamespace(text="trivial", usage_metadata=types.GenerateContentResponseUsageMetadata(
        prompt_token_count=10, candidates_token_count=2, thoughts_token_count=3, total_token_count=15,
    ))


def _gemini_api_error(code, status, message="error details", details=None):
    return errors.ClientError(code, {"error": {"status": status, "message": message, "details": details or []}})


def test_gemini_token_counts_and_default_rpm(gemini):
    gemini.replies += [_gemini_reply(), _gemini_reply()]
    backend = GeminiAPIBackend("test-model")
    response = backend.generate("prove True", seed=17)
    assert response.text == "trivial"
    assert response.model == "test-model"
    assert (response.prompt_tokens, response.completion_tokens, response.thinking_tokens, response.total_tokens) == (
        10, 2, 3, 15,
    )
    assert gemini.clients[0]["vertexai"] is False
    assert gemini.clients[0]["http_options"].retry_options.attempts == 1
    assert gemini.calls[0][1]["config"].seed == 17
    response = backend.generate("prove True", seed=17)
    assert gemini.waits == [5]
    assert response.elapsed_seconds == 5


def test_gemini_rate_limit_retries_and_caps(gemini):
    gemini.replies += [
        _gemini_api_error(429, "RESOURCE_EXHAUSTED", "private service detail"),
        _gemini_api_error(503, "RESOURCE_EXHAUSTED"),
        _gemini_api_error(429, "RESOURCE_EXHAUSTED", "private service detail"),
    ]
    backend = GeminiAPIBackend("test-model", rpm=10, max_retries=2)
    with pytest.raises(LLMBackendError, match=r"HTTP 429 RESOURCE_EXHAUSTED$") as error:
        backend.generate("prove True", seed=0)
    assert error.value.__suppress_context__
    assert [time for time, _ in gemini.calls] == [0, 6, 16]
    assert len(gemini.clients) == 1


def test_gemini_daily_quota_stops_without_retry(gemini):
    gemini.replies += [_gemini_api_error(429, "RESOURCE_EXHAUSTED", details=[{
        "@type": "type.googleapis.com/google.rpc.QuotaFailure",
        "violations": [{"quotaId": "GenerateRequestsPerDayPerProjectPerModel-FreeTier"}],
    }])]
    with pytest.raises(LLMBackendError, match="quota exhausted"):
        GeminiAPIBackend("test-model").generate("prove True", seed=0)
    assert len(gemini.calls) == 1
    assert not gemini.waits


def test_gemini_auto_fallback_requires_explicit_format_error(gemini):
    gemini.replies += [_gemini_api_error(400, "INVALID_ARGUMENT", "Unsupported API key format"), _gemini_reply()]
    backend = GeminiAPIBackend("test-model", api_key="synthetic-placeholder")
    assert backend.generate("prove True", seed=0).text == "trivial"
    assert backend.active_mode == "vertex_express"
    assert [client["vertexai"] for client in gemini.clients] == [False, True]
    assert gemini.waits == [5]


@pytest.mark.parametrize(("code", "status"), [
    (403, "PERMISSION_DENIED"), (402, "FAILED_PRECONDITION"), (402, "RESOURCE_EXHAUSTED"),
])
def test_gemini_auth_and_billing_errors_stop(gemini, code, status):
    gemini.replies += [_gemini_api_error(code, status)]
    with pytest.raises(LLMBackendError, match=f"HTTP {code} {status}"):
        GeminiAPIBackend("test-model").generate("prove True", seed=0)
    assert len(gemini.calls) == len(gemini.clients) == 1


def test_probe_cli_loads_project_dotenv_without_exporting(gemini, tmp_path, monkeypatch, capsys):
    project_src = tmp_path / "src" / "lean_prover_agent"
    project_src.mkdir(parents=True)
    (project_src / "cli.py").touch()
    (tmp_path / ".env").write_text("GEMINI_API_KEY=synthetic-placeholder\n", encoding="utf-8")
    monkeypatch.setattr("lean_prover_agent.cli.__file__", str(project_src / "cli.py"))
    monkeypatch.delenv("GEMINI_API_KEY")
    gemini.replies += [_gemini_reply()]
    assert main(["probe-gemini", "--gemini-mode", "vertex_express"]) == 0
    assert gemini.clients[0]["api_key"] == "synthetic-placeholder"
    assert gemini.clients[0]["vertexai"] is True
    assert "synthetic-placeholder" not in capsys.readouterr().out
