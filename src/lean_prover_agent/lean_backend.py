import asyncio
import json
import math
import os
import re
import shlex
import subprocess
from time import perf_counter
from typing import Any

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

from .config import AgentConfig
from .models import THEOREM_NAME_PATTERN, LeanCheckResult, LeanDiagnostic

# Preserve Lean's one-based lines and zero-based columns.
_GOAL_HEADER = re.compile(r"(?im)^[ \t]*(?:unsolved goals|goal state)[ \t]*:?[ \t]*\n")
_SORRY_WARNING = re.compile(r"\b(?:declaration|theorem) uses [\u0027\u0060]sorry[\u0027\u0060]")
_ENV = r'''export PATH="$HOME/.elan/bin:$HOME/.local/bin:$(dirname "$PWD")/.venv/bin:$PATH"'''
_COMPILE = r'''
set -eu
cd -- "$1"
''' + _ENV + r'''
project=$(pwd -P)
temp_root=$(realpath -m -- "$2")
case "$temp_root/" in
    "$project/"*) echo "Temporary root must be outside the Lean project" >&2; exit 125 ;;
esac
mkdir -p -- "$temp_root"
run_dir=$(mktemp -d "$temp_root/verify.XXXXXXXX")
trap 'rm -f -- "$run_dir/Candidate.lean"; rmdir -- "$run_dir"' EXIT
cat > "$run_dir/Candidate.lean"
timeout --kill-after=2s "$3" "$4" env lean --json "$run_dir/Candidate.lean"
'''


class LeanBackendError(RuntimeError):
    """The verifier could not run or observe a complete Lean invocation."""


class LeanTimeoutError(LeanBackendError):
    """Lean exceeded the verification time limit."""


def parse_lean_output(output: str) -> list[LeanDiagnostic]:
    diagnostics = []
    for line in output.splitlines():
        try:
            message = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(message, dict) or "severity" not in message or "data" not in message:
            continue
        start = message.get("pos") or {}
        end = message.get("endPos") or {}
        diagnostics.append(LeanDiagnostic(
            severity=message["severity"],
            message=message["data"],
            file=message.get("fileName"),
            line=start.get("line"),
            column=start.get("column"),
            end_line=end.get("line"),
            end_column=end.get("column"),
        ))
    return diagnostics


def extract_goals(diagnostics: list[LeanDiagnostic]) -> list[str]:
    goals = []
    for diagnostic in diagnostics:
        match = _GOAL_HEADER.search(diagnostic.message)
        if match:
            goal = diagnostic.message[match.end():].strip()
            if goal:
                goals.append(goal)
    return goals


def parse_axioms(diagnostics: list[LeanDiagnostic], theorem_name: str,
                 *, command_line: int | None = None) -> list[str] | None:
    prefix = f"'{theorem_name}'"
    for diagnostic in reversed(diagnostics):
        if diagnostic.severity != "information":
            continue
        if command_line is not None and diagnostic.line != command_line:
            continue
        message = diagnostic.message.strip()
        if message == f"{prefix} does not depend on any axioms":
            return []
        match = re.fullmatch(re.escape(prefix) + r" depends on axioms: \[(.*?)\]", message, re.S)
        if match:
            return [axiom.strip() for axiom in match[1].split(",") if axiom.strip()]
    return None


def _command(config: AgentConfig, script: str, *args: str) -> list[str]:
    shell = ["bash", "-c", script, "lean-prover-agent", *args]
    if config.lean_mode == "ssh":
        return ["ssh", "-o", "BatchMode=yes", config.ssh_host, shlex.join(shell)]
    return shell


class LeanVerifier:
    def __init__(self, config: AgentConfig):
        self.config = config

    def version(self) -> str:
        command = _command(
            self.config, 'cd -- "$1" && ' + _ENV + ' && "$2" env lean --version',
            self.config.lean_project_dir, self.config.lake_command,
        )
        try:
            process = subprocess.run(command, capture_output=True, text=True, encoding="utf-8",
                                     timeout=self.config.timeout_seconds, check=True)
        except (OSError, subprocess.SubprocessError) as exc:
            raise LeanBackendError(f"Unable to check Lean version: {exc}") from exc
        return process.stdout.strip()

    def check(self, source: str, theorem_name: str | None = None) -> LeanCheckResult:
        source = source.replace("\r\n", "\n").replace("\r", "\n")
        command_line = None
        if theorem_name is not None:
            if not re.fullmatch(THEOREM_NAME_PATTERN, theorem_name):
                raise ValueError(f"Invalid Lean theorem name: {theorem_name!r}")
            source = source.rstrip()
            command_line = source.count("\n") + 3
            source = f"{source}\n\n#print axioms {theorem_name}\n"
        config = self.config
        command = _command(
            config, _COMPILE, config.lean_project_dir, config.tmp_root,
            str(math.ceil(config.timeout_seconds)), config.lake_command,
        )
        for attempt in range(config.max_retries + 1):
            started = perf_counter()
            try:
                process = subprocess.run(
                    command, input=source.encode("utf-8"), capture_output=True,
                    timeout=math.ceil(config.timeout_seconds) + 15,
                )
                stdout = process.stdout.decode("utf-8")
                stderr = process.stderr.decode("utf-8", errors="replace")
                output = "\n".join(filter(None, (stdout, stderr)))
                diagnostics = parse_lean_output(output)
                if process.returncode == 124:
                    raise LeanTimeoutError("Lean compilation timed out")
                if process.returncode not in (0, 1) or (process.returncode and not diagnostics):
                    raise LeanBackendError(f"Lean invocation exited with {process.returncode}: {output.strip()}")
                axioms = parse_axioms(
                    diagnostics, theorem_name, command_line=command_line,
                ) if theorem_name else None
                return LeanCheckResult(
                    returncode=process.returncode,
                    elapsed_seconds=perf_counter() - started,
                    diagnostics=diagnostics,
                    goals=extract_goals(diagnostics),
                    has_sorry="sorryAx" in (axioms or []) or any(
                        d.severity == "warning" and _SORRY_WARNING.search(d.message)
                        for d in diagnostics
                    ),
                    axioms=axioms,
                    raw_output=output,
                )
            except (OSError, UnicodeDecodeError, subprocess.TimeoutExpired, LeanBackendError) as exc:
                if attempt == config.max_retries:
                    if isinstance(exc, (subprocess.TimeoutExpired, LeanTimeoutError)):
                        raise LeanTimeoutError("Lean compilation timed out") from exc
                    raise LeanBackendError(str(exc)) from exc
        raise AssertionError("unreachable")


class LeanLSPAdapter:
    """One stdio MCP session per query, using paths the Lean LSP server allows."""

    def __init__(self, config: AgentConfig):
        self.config = config

    async def _request(self, name: str | None, arguments: dict[str, Any]) -> Any:
        command, *args = _command(
            self.config,
            'cd -- "$1" && ' + _ENV + ' && exec "$2" --lean-project-path "$PWD"',
            self.config.lean_project_dir, self.config.lsp_command,
        )
        params = StdioServerParameters(command=command, args=args, env=os.environ.copy())
        async with asyncio.timeout(self.config.timeout_seconds):
            async with stdio_client(params) as (reader, writer):
                async with ClientSession(reader, writer) as session:
                    await session.initialize()
                    if name is None:
                        return sorted(tool.name for tool in (await session.list_tools()).tools)
                    response = await session.call_tool(name, arguments)
        payload = response.model_dump(mode="json", by_alias=True, exclude_none=True)
        if payload.get("isError"):
            raise LeanBackendError(f"{name}: {payload.get('content')}")
        return payload

    async def probe(self) -> list[str]:
        """Return advertised tools, or raise if the server cannot be reached."""
        return await self._request(None, {})

    async def goal(self, file_path: str, line: int, column: int | None = None) -> dict[str, Any]:
        arguments = {"file_path": file_path, "line": line}
        if column is not None:
            arguments["column"] = column
        return await self._request("lean_goal", arguments)

    async def diagnostics(self, file_path: str) -> dict[str, Any]:
        return await self._request("lean_diagnostic_messages", {"file_path": file_path})
