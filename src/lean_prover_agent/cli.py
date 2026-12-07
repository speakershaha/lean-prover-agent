import argparse
import asyncio
import json
import os
import re
import shutil
import sys
from pathlib import Path
from typing import get_args

from dotenv import dotenv_values

from .config import AgentConfig
from .dataset import load_benchmark
from .eval_harness import ABLATION_MODES, run_evaluation
from .lean_backend import LeanBackendError, LeanLSPAdapter, LeanVerifier
from .llm_backend import CodexCLIBackend, GeminiAPIBackend, LLMBackendError, MockLLMBackend, OpenAICompatibleBackend
from .models import RunMode
from .runner import ProofRunner


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Generate and verify Lean 4 proofs")
    lean = argparse.ArgumentParser(add_help=False)
    lean.add_argument("--lean-mode", choices=("local", "ssh"), default="ssh")
    lean.add_argument("--ssh-host", default=AgentConfig.model_fields["ssh_host"].default)
    lean.add_argument("--lean-project-dir", default=AgentConfig.model_fields["lean_project_dir"].default)
    lean.add_argument("--lean-tmp-dir")
    lean.add_argument("--timeout", type=float, default=120)
    lean.add_argument("--max-retries", type=int, default=0)
    benchmark = argparse.ArgumentParser(add_help=False)
    benchmark.add_argument("--bench", type=Path, default=Path("benchmarks/smoke_5.json"))

    commands = parser.add_subparsers(dest="command", required=True)
    env = commands.add_parser("check-env", parents=[lean])
    env.add_argument("--probe-lsp", action="store_true")
    validate = commands.add_parser("validate-bench", parents=[benchmark, lean])
    validate.add_argument("benchmark_file", nargs="?", type=Path, help="Benchmark to validate and compile")
    validate.add_argument("--compile", action=argparse.BooleanOptionalAction, default=None)
    report = commands.add_parser("render-report")
    report.add_argument("--run-dir", type=Path, required=True)
    proofs = commands.add_parser("verify-proofs", parents=[lean])
    proofs.add_argument("--proof-dir", type=Path, default=Path("verified_proofs"))

    strategy = argparse.ArgumentParser(add_help=False)
    backends = ("mock", "codex", "openai-compatible", "gemini")
    strategy.add_argument("--backend", choices=backends)
    for tier in ("l1", "l2"):
        strategy.add_argument(f"--{tier}-backend", choices=backends)
        strategy.add_argument(f"--{tier}-model")
        strategy.add_argument(f"--{tier}-reasoning-effort")
    strategy.add_argument("--model")
    strategy.add_argument("--reasoning-effort")
    strategy.add_argument("--base-url")
    strategy.add_argument("--api-key-env", default="OPENAI_API_KEY")
    strategy.add_argument("--llm-timeout", type=float, default=180)
    gemini_modes = ("auto", "ai_studio", "vertex_express")
    strategy.add_argument("--gemini-mode", choices=gemini_modes, default="auto")
    strategy.add_argument("--gemini-rpm", type=float, default=12)
    strategy.add_argument("--gemini-max-retries", type=int, default=3)
    strategy.add_argument("--max-rounds", type=int, default=3)
    strategy.add_argument("--stagnation-threshold", type=int, default=3)
    strategy.add_argument("--branch-budget", type=int, default=3)
    strategy.add_argument("--escalate-after-rounds", type=int, default=2)
    strategy.add_argument("--token-price-per-million", action="append", default=[], metavar="MODEL_OR_TIER=USD")
    run = commands.add_parser("run-mvp", parents=[benchmark, lean, strategy])
    run.add_argument("--mode", choices=get_args(RunMode), default="baseline")
    run.add_argument("--seed", type=int, default=0)
    run.add_argument("--cache-dir", type=Path, default=Path(".lean-agent-cache"))
    evaluate = commands.add_parser("run-eval", parents=[lean, strategy])
    evaluate.add_argument("--bench", type=Path, default=Path("benchmarks/eval_30.json"))
    evaluate.add_argument("--traps", type=Path, default=Path("benchmarks/false_traps_5.json"))
    evaluate.add_argument("--run-dir", type=Path, required=True)
    evaluate.add_argument("--group", choices=get_args(RunMode), action="append")
    evaluate.add_argument("--seeds", type=int, nargs="+", default=[0])
    evaluate.add_argument("--k", type=int, default=1)

    probe = commands.add_parser("probe-gemini", help="Send a single short Gemini generation request")
    probe.add_argument("--model", default="gemini-2.5-flash-lite")
    probe.add_argument("--gemini-mode", choices=gemini_modes, default="auto")
    probe.add_argument("--max-output-tokens", type=int, default=16)
    return parser


def _gemini_api_key() -> str | None:
    if key := os.environ.get("GEMINI_API_KEY"):
        return key
    for root in (Path(__file__).resolve().parents[2], Path.cwd(), *Path.cwd().parents):
        if (root / "src" / "lean_prover_agent" / "cli.py").is_file():
            return dotenv_values(root / ".env", interpolate=False).get("GEMINI_API_KEY")
    return None


def _make_backend(args, kind: str, model: str | None, reasoning_effort: str | None):
    if kind == "mock":
        return MockLLMBackend(lambda *_: "first | rfl | ring | omega | nlinarith | (simp; done)",
                              model=model or "mock-tactics")
    if kind == "codex":
        return CodexCLIBackend(model, reasoning_effort, timeout_seconds=args.llm_timeout)
    if kind == "gemini":
        return GeminiAPIBackend(model, api_key=_gemini_api_key(), api_mode=args.gemini_mode,
                                rpm=args.gemini_rpm, max_retries=args.gemini_max_retries,
                                timeout_seconds=args.llm_timeout)
    return OpenAICompatibleBackend(model, args.base_url, api_key_env=args.api_key_env,
                                   timeout_seconds=args.llm_timeout)


def main(argv: list[str] | None = None) -> int:
    parser = _parser()
    args = parser.parse_args(argv)
    modes = tuple(args.group or ABLATION_MODES) if args.command == "run-eval" else (getattr(args, "mode", None),)
    primary = l1 = l2 = None
    if args.command in {"run-mvp", "run-eval"}:
        if any(mode not in {"full_routed", "deterministic_only"} for mode in modes):
            primary = (args.backend or args.l1_backend, args.model or args.l1_model,
                       args.reasoning_effort or args.l1_reasoning_effort)
        if "full_routed" in modes:
            l1 = (args.l1_backend or args.backend, args.l1_model or args.model,
                  args.l1_reasoning_effort or args.reasoning_effort)
            l2 = (args.l2_backend or l1[0], args.l2_model or l1[1], args.l2_reasoning_effort or l1[2])
    backend_specs = dict.fromkeys(spec for spec in (primary, l1, l2) if spec is not None)
    for kind, model, _ in backend_specs:
        if not kind:
            parser.error("Specify --backend or --l1-backend")
        if kind == "openai-compatible" and (not model or not args.base_url):
            parser.error("openai-compatible requires a model and --base-url")
        if kind == "gemini" and not model:
            parser.error("gemini requires a model")
    try:
        if args.command == "render-report":
            from .reporting import render_report

            for path in render_report(args.run_dir):
                print(path)
            return 0
        if args.command == "probe-gemini":
            backend = GeminiAPIBackend(
                args.model, api_key=_gemini_api_key(), api_mode=args.gemini_mode,
                max_retries=0, timeout_seconds=30, max_output_tokens=args.max_output_tokens,
            )
            response = backend.generate("Reply with OK and nothing else.", seed=0)
            print(json.dumps({"mode": backend.active_mode, "model": response.model,
                              "total_tokens": response.total_tokens}))
            return 0

        prices = {}
        for entry in getattr(args, "token_price_per_million", []):
            name, separator, rate = entry.partition("=")
            if not name or not separator:
                raise ValueError("Token prices use MODEL_OR_TIER=USD")
            prices[name] = float(rate)
        config = AgentConfig(
            lean_mode=args.lean_mode, ssh_host=args.ssh_host, lean_project_dir=args.lean_project_dir,
            lean_tmp_dir=args.lean_tmp_dir, timeout_seconds=args.timeout, max_retries=args.max_retries,
            max_rounds=getattr(args, "max_rounds", 3),
            stagnation_threshold=getattr(args, "stagnation_threshold", 3),
            branch_budget=getattr(args, "branch_budget", 3),
            escalate_after_rounds=getattr(args, "escalate_after_rounds", 2),
            token_prices_per_million=prices,
            llm_timeout_seconds=getattr(args, "llm_timeout", 180),
            cache_dir=(args.run_dir / "checkpoints" if args.command == "run-eval"
                       else getattr(args, "cache_dir", Path(".lean-agent-cache"))),
        )
        verifier = LeanVerifier(config)
        if args.command == "check-env":
            print(verifier.version())
            print(f"Codex CLI: {shutil.which('codex') or 'unavailable'}")
            if args.probe_lsp:
                print(json.dumps(asyncio.run(LeanLSPAdapter(config).probe())))
            return 0

        if args.command == "verify-proofs":
            from .proof_verification import verify_proofs

            results = verify_proofs(args.proof_dir, verifier)
            for path, check, audit in results:
                print(f"{path}: {'PASS' if audit.passed else 'FAIL'} · axioms={check.axioms if check else None}")
                if not audit.passed:
                    print("\n".join(audit.violations), file=sys.stderr)
                    if check:
                        print(check.raw_output, file=sys.stderr)
            return 0 if all(audit.passed for _, _, audit in results) else 1

        bench = getattr(args, "benchmark_file", None) or args.bench
        problems = load_benchmark(bench)
        if args.command == "validate-bench":
            print(f"Validated {len(problems)} problem specs from {bench}")
            compile_benchmark = args.compile if args.compile is not None else args.benchmark_file is not None
            if not compile_benchmark:
                return 0
            passed = True
            for problem in problems:
                check = verifier.check(problem.lean_source, problem.theorem_name)
                warnings = [d.message for d in check.diagnostics if d.severity == "warning"]
                valid = (check.compiled and check.has_sorry and "sorryAx" in (check.axioms or [])
                         and all(re.search(r"uses ['`]sorry['`]", warning) for warning in warnings))
                passed &= valid
                print(f"{problem.problem_id}: {'PASS' if valid else 'FAIL'} ({check.elapsed_seconds:.3f}s)")
                if not valid:
                    print(check.raw_output, file=sys.stderr)
            return 0 if passed else 1

        backends = {spec: _make_backend(args, *spec) for spec in backend_specs}
        runner = ProofRunner(config, verifier, backends.get(primary),
                             l1_backend=backends.get(l1), l2_backend=backends.get(l2))
        if args.command == "run-eval":
            summary = run_evaluation(runner, problems, load_benchmark(args.traps),
                                     modes=modes, seeds=tuple(args.seeds), k=args.k,
                                     run_dir=args.run_dir, lean_version=verifier.version())
            print(f"{summary['status']} · {args.run_dir / 'summary.json'}")
            return 3 if summary["status"] == "quota_exhausted" else 0

        proved = 0
        for problem in problems:
            result, cached = runner.run(problem, mode=args.mode, seed=args.seed)
            proved += result.proved
            summary = {
                "problem_id": result.problem_id, "proved": result.proved,
                "attempts": len(result.attempts), "cached": cached,
            }
            if result.proof_tree is not None:
                summary["backtrack_events"] = len(result.proof_tree.backtrack_events)
                summary["pruned_nodes"] = result.proof_tree.pruned_nodes
                summary["prompt_chars_saved"] = sum(
                    attempt.prompt_metrics.prompt_chars_saved
                    for attempt in result.attempts if attempt.prompt_metrics is not None
                )
            if result.telemetry is not None:
                summary["status"] = result.status
                summary["telemetry"] = result.telemetry.model_dump()
                summary["falsification"] = result.falsification.model_dump()
            print(json.dumps(summary), flush=True)
        print(f"Proved {proved}/{len(problems)}. Results: {config.cache_dir}")
        return 0 if proved == len(problems) else 1
    except (ValueError, OSError, LeanBackendError, LLMBackendError, TimeoutError, ExceptionGroup) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
