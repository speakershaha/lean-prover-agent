"""Run and summarize reproducible proof-search trials."""

import hashlib
import json
import os
import re
from collections import Counter
from math import comb
from pathlib import Path
from statistics import mean
from tempfile import NamedTemporaryFile
from time import perf_counter

from pydantic import BaseModel, Field

from .llm_backend import CodexCLIBackend, LLMBackendError, QuotaExhaustedError
from .models import AttemptRecord, ProblemRunResult, ProblemSpec, RunMode
from .proof_tree import goal_signature
from .runner import ProofRunner


ABLATION_MODES: tuple[RunMode, ...] = ("baseline", "naive_loop", "tree_audited", "full_routed")
DIFFICULTIES = ("easy", "medium", "hard")
TIERS = ("L0", "L1", "L2", "falsified", "unsolved")
ERROR_CATEGORIES = (
    "mathlib_api_hallucination", "type_coercion_mismatch", "high_level_strategy_gap",
    "tactic_stagnation_loop", "audit_reward_hacking_blocked", "timeout_or_budget_exhausted",
    "false_conjecture_rejected", "other",
)
_QUOTA = re.compile(r"\b(?:402|429)\b|resource_exhausted|quota (?:is )?exhausted|"
                    r"insufficient[_ ]quota|billing[_ ](?:disabled|required|not_enabled)", re.I)


class Trial(BaseModel):
    elapsed_seconds: float = Field(ge=0)
    result: ProblemRunResult


def classify_failure(attempt: AttemptRecord, *, stagnated: bool = False,
                     branch_exhausted: bool = False) -> str | None:
    """Assign one observed category per unsuccessful candidate, in evidence order."""
    check = attempt.check
    audit = attempt.audit
    if check and check.verified and (audit is None or audit.passed):
        return None
    if attempt.falsification and attempt.falsification.status == "counterexample_found":
        return "false_conjecture_rejected"
    if audit and (not audit.static_checks_passed or audit.compiled):
        return "audit_reward_hacking_blocked"
    # Lean may insert sorryAx while recovering from a failed tactic. Its presence
    # in a non-compiling candidate is not evidence of an audit bypass.
    if check and check.compiled and (check.has_sorry or (check.axioms is not None and not check.verified)):
        return "audit_reward_hacking_blocked"
    diagnostics = " ".join(d.message for d in check.diagnostics if d.severity == "error") if check else ""
    diagnostic = (diagnostics or (check.raw_output if check else "")).lower()
    if (check and check.returncode == 124) or re.search(r"time(?:d?\s*out|out)|heartbeats|recursion depth", diagnostic):
        return "timeout_or_budget_exhausted"
    if re.search(r"unknown (?:constant|identifier|tactic|field)|invalid field", diagnostic):
        return "mathlib_api_hallucination"
    if re.search(r"type mismatch|failed to coerce|coe(?:rcion)? mismatch|typeclass instance|failed to synthesize", diagnostic):
        return "type_coercion_mismatch"
    if stagnated:
        return "tactic_stagnation_loop"
    if branch_exhausted:
        return "timeout_or_budget_exhausted"
    if check and (check.goals or re.search(r"unsolved goals|could not close the goal|tactic .* failed|no applicable",
                                           diagnostic)):
        return "high_level_strategy_gap"
    return "other"


def trial_errors(result: ProblemRunResult) -> Counter:
    counts = Counter()
    if result.status == "falsified":
        counts["false_conjecture_rejected"] += 1
    events = {event.round_number: event.reason for event in result.proof_tree.backtrack_events} if result.proof_tree else {}
    previous = None
    for attempt in filter(None, [result.l0_attempt, *result.attempts]):
        reason = events.get(attempt.round_number)
        signature = goal_signature(attempt.check.goals) if attempt.check else None
        repeated = (
            signature is not None and previous is not None and
            (signature, attempt.response.text.strip()) == previous
        )
        category = classify_failure(attempt, stagnated=repeated or reason in {"repeated_goal", "stagnant_error"},
                                    branch_exhausted=reason == "branch_budget")
        if category:
            counts[category] += 1
        if attempt.tier != "L0":
            previous = (signature, attempt.response.text.strip())
    return counts


def write_json(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=path.parent, suffix=".tmp", delete=False) as file:
        temporary = Path(file.name)
    try:
        temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def _rate(numerator: int, denominator: int) -> float | None:
    return numerator / denominator if denominator else None


def _pass_metrics(problem_ids: list[str], trials: dict[str, list[Trial]], k: int) -> dict:
    eligible = [trials[problem_id] for problem_id in problem_ids if len(trials[problem_id]) >= k]
    pairs = [(len(items), sum(trial.result.proved for trial in items)) for items in eligible]
    estimates = [1 - (comb(n - c, k) / comb(n, k) if n - c >= k else 0) for n, c in pairs]
    return {
        "problems_evaluated": len(eligible),
        "problems_planned": len(problem_ids),
        "problems_solved": sum(c > 0 for _, c in pairs),
        "pass_at_1": mean(c / n for n, c in pairs) if pairs else None,
        "pass_at_k": mean(estimates) if estimates else None,
    }


def _tokens(attempt: AttemptRecord) -> int | None:
    response = attempt.response
    if response.total_tokens is not None:
        return response.total_tokens
    if response.prompt_tokens is not None and response.completion_tokens is not None:
        return response.prompt_tokens + response.completion_tokens + (response.thinking_tokens or 0)
    return None


def summarize_group(mode: RunMode, problems: list[ProblemSpec], trap_ids: set[str], trials: list[Trial],
                    *, k: int, planned: int, max_rounds: int, prices: dict[str, float],
                    backend_models: dict[str, str]) -> dict:
    proofs = [problem for problem in problems if problem.problem_id not in trap_ids]
    by_problem: dict[str, list[Trial]] = {problem.problem_id: [] for problem in problems}
    for trial in trials:
        by_problem[trial.result.problem_id].append(trial)
    pass_rates = {
        name: _pass_metrics([p.problem_id for p in proofs if name == "overall" or p.difficulty == name],
                            by_problem, k)
        for name in ("overall", *DIFFICULTIES)
    }
    tiers, errors, methods = Counter(), Counter(), Counter()
    model_calls = tokens = missing_usage = missing_price = saved_chars = full_chars = 0
    cached_input_tokens = None
    total_cost = 0.0
    trap_results = []
    for trial in trials:
        result = trial.result
        tiers[result.telemetry.solved_at_tier if result.telemetry else "L1" if result.proved else "unsolved"] += 1
        errors.update(trial_errors(result))
        if result.problem_id in trap_ids:
            trap_results.append(result)
            if result.status == "falsified":
                methods[result.falsification.method] += 1
        for attempt in result.attempts:
            model_calls += 1
            count = _tokens(attempt)
            tokens += count or 0
            if attempt.response.cached_input_tokens is not None:
                cached_input_tokens = (cached_input_tokens or 0) + attempt.response.cached_input_tokens
            missing_usage += count is None
            tier = attempt.tier or "L1"
            rate = prices.get(attempt.response.model, prices.get(backend_models.get(tier), prices.get(tier)))
            missing_price += rate is None
            total_cost += (count or 0) * (rate or 0) / 1_000_000
            if metrics := attempt.prompt_metrics:
                saved_chars += metrics.prompt_chars_saved
                full_chars += metrics.full_history_prompt_chars
    intercepted = [r for r in trap_results if r.status == "falsified" and not r.attempts]
    return {
        "mode": mode, "k": k, "completed_trials": len(trials), "planned_trials": planned, "pass": pass_rates,
        "mean_repair_rounds": _rate(sum(max(0, len(t.result.attempts) - 1) for t in trials), len(trials)),
        "mean_elapsed_seconds": mean(t.elapsed_seconds for t in trials) if trials else None,
        "model_calls": model_calls, "total_tokens": tokens, "mean_tokens": _rate(tokens, len(trials)),
        "cached_input_tokens": cached_input_tokens,
        "calls_missing_token_usage": missing_usage, "calls_missing_token_prices": missing_price,
        "estimated_cost_usd": total_cost if trials and not (missing_usage or missing_price) else None,
        "context_compression_ratio": _rate(saved_chars, full_chars),
        "tier_counts": {tier: tiers[tier] for tier in TIERS},
        "tier_shares": {tier: _rate(tiers[tier], len(trials)) for tier in TIERS},
        "false_traps": {
            "trials": len(trap_results), "early_intercepts": len(intercepted),
            "early_intercept_rate": _rate(len(intercepted), len(trap_results)),
            "counterexample_methods": dict(methods),
            "falsifier_total_seconds": sum(r.falsification.elapsed_s for r in trap_results if r.falsification),
            "model_calls_before_intercept": sum(len(r.attempts) for r in intercepted),
            "potential_model_rounds_avoided_upper_bound": len(intercepted) * max_rounds,
        },
        "error_taxonomy": {name: errors[name] for name in ERROR_CATEGORIES},
    }


def run_evaluation(runner: ProofRunner, problems: list[ProblemSpec], traps: list[ProblemSpec], *,
                   modes: tuple[RunMode, ...], seeds: tuple[int, ...], k: int,
                   run_dir: Path, lean_version: str) -> dict:
    if not modes or len(set(modes)) != len(modes) or set(modes) - {*ABLATION_MODES, "deterministic_only"}:
        raise ValueError("Choose distinct evaluation groups")
    if not 1 <= k <= len(seeds) or len(set(seeds)) != len(seeds):
        raise ValueError("pass@k requires at least k distinct seeds")
    if modes == ("deterministic_only",) and (len(seeds) != 1 or k != 1):
        raise ValueError("Run the deterministic reference with one seed and k=1")
    cases = [*problems, *traps]
    trap_ids = {p.problem_id for p in traps}
    if not problems or len({p.problem_id for p in cases}) != len(cases):
        raise ValueError("Provide a proof set and give every evaluation problem a distinct ID")
    config = runner.config.model_dump(mode="json", exclude={"cache_dir"})
    backends = [runner.backend, runner.router.l1_backend, runner.router.l2_backend,
                runner.audit.back_translation.backend]
    identity = [3, lean_version, config, [p.model_dump(mode="json", exclude={"title"}) for p in cases],
                sorted(trap_ids), modes, seeds, k, [b.cache_identity if b else None for b in backends]]
    fingerprint = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()
    plan_file = run_dir / "plan.json"
    plan = {"fingerprint": fingerprint, "lean_version": lean_version, "groups": list(modes),
            "seeds": list(seeds), "k": k}
    if plan_file.exists() and json.loads(plan_file.read_text(encoding="utf-8")) != plan:
        raise ValueError("Run directory contains a different evaluation plan")
    write_json(plan_file, plan)
    mode_seeds = {mode: seeds[:1] if mode == "deterministic_only" else seeds for mode in modes}
    completed = {mode: [] for mode in modes}
    pending = []
    for mode in modes:
        for problem in cases:
            for seed in mode_seeds[mode]:
                path = run_dir / "trials" / mode / problem.problem_id / f"{seed}.json"
                if path.exists():
                    trial = Trial.model_validate_json(path.read_bytes())
                    if (trial.result.mode, trial.result.problem_id, trial.result.seed) != (mode, problem.problem_id, seed):
                        raise ValueError(f"Trial identity does not match its path: {path}")
                    completed[mode].append(trial)
                else:
                    pending.append((mode, problem, seed, path))

    status = "complete"
    try:
        for mode, problem, seed, path in pending:
            started = perf_counter()
            result, _ = runner.run(problem, mode=mode, seed=seed)
            trial = Trial(result=result, elapsed_seconds=perf_counter() - started)
            write_json(path, trial.model_dump(mode="json"))
            completed[mode].append(trial)
    except QuotaExhaustedError:
        status = "quota_exhausted"
    except LLMBackendError as exc:
        if not _QUOTA.search(str(exc)):
            raise
        status = "quota_exhausted"

    groups = {}
    for mode in modes:
        primary = runner.router.l1_backend if mode == "full_routed" else runner.backend
        tiers = {"L1": primary} if mode != "deterministic_only" else {}
        if mode == "full_routed":
            tiers["L2"] = runner.router.l2_backend
        models = {tier: backend.model for tier, backend in tiers.items() if backend is not None}
        group = summarize_group(mode, cases, trap_ids, completed[mode], k=min(k, len(mode_seeds[mode])),
                                planned=len(cases) * len(mode_seeds[mode]), max_rounds=runner.config.max_rounds,
                                prices=runner.config.token_prices_per_million, backend_models=models)
        group["backend_models"] = models
        group["backend_reasoning_efforts"] = {
            tier: backend.reasoning_effort for tier, backend in tiers.items()
            if isinstance(backend, CodexCLIBackend)
        }
        groups[mode] = group
    summary = {"schema_version": 1, "status": status, "lean_version": lean_version, "groups": groups}
    write_json(run_dir / "summary.json", summary)
    return summary
