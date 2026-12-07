import hashlib
import json
import os
from pathlib import Path
from tempfile import NamedTemporaryFile
from time import perf_counter
from typing import get_args

from .audit import AuditHarness, candidate_source
from .config import AgentConfig
from .lean_backend import LeanTimeoutError, LeanVerifier
from .llm_backend import LLMBackend
from .models import AttemptRecord, LeanCheckResult, LeanDiagnostic, ProblemRunResult, ProblemSpec, RunMode
from .proof_tree import PromptMetrics, ProofTree, StagnationDetector, build_compressed_prompt
from .router import MathlibRetriever, TieredProverRouter, tactic_body


def _prompt(problem: ProblemSpec, previous: AttemptRecord | None) -> str:
    prompt = (
        "Solve the Lean 4 theorem below. Reply only with the tactic body that replaces "
        "the sorry after := by. Keep the imports and theorem statement fixed. "
        "Do not use sorry, admit, or introduce axioms.\n\n" + problem.lean_source
    )
    return prompt if previous is None else prompt + _feedback_prompt(previous)


def _feedback_prompt(previous: AttemptRecord) -> str:
    prompt = "\n\nPrevious tactic body:\n" + previous.response.text
    if previous.format_error:
        return prompt + "\n\nResponse format error:\n" + previous.format_error
    if previous.audit and previous.audit.violations:
        prompt += "\n\nAudit violations:\n" + "\n".join(previous.audit.violations)
    check = previous.check
    if check is None:
        if previous.audit:
            return prompt
        raise ValueError("Previous attempt is missing its Lean result")
    messages = [
        f"{d.severity} at {d.line}:{d.column}: {d.message}"
        for d in check.diagnostics
    ]
    prompt += "\n\nLean diagnostics:\n" + ("\n\n".join(messages) or check.raw_output or "(none)")
    if check.goals:
        prompt += "\n\nUnsolved goals:\n" + "\n\n".join(check.goals)
    if check.has_sorry:
        prompt += "\n\nThe candidate uses sorry or sorryAx."
    prompt += f"\n\nDetected axioms: {check.axioms!r}"
    return prompt


class ProofRunner:
    def __init__(self, config: AgentConfig, verifier: LeanVerifier, backend: LLMBackend | None = None,
                 *, audit: AuditHarness | None = None, l1_backend: LLMBackend | None = None,
                 l2_backend: LLMBackend | None = None, retriever: MathlibRetriever | None = None):
        self.config = config
        self.verifier = verifier
        self.backend = backend
        self.audit = audit or AuditHarness()
        l1_backend = l1_backend or backend
        l2_backend = l2_backend or l1_backend
        reviewer = self.audit.back_translation.backend
        if reviewer is not None and any(reviewer is model for model in (backend, l1_backend, l2_backend)):
            raise ValueError("Back-translation requires a separate LLM backend")
        self.router = TieredProverRouter(config, verifier, self.audit, l1_backend, l2_backend, retriever)

    def run(self, problem: ProblemSpec, *, mode: RunMode, seed: int) -> tuple[ProblemRunResult, bool]:
        """Run one problem and return the result and whether it came from disk."""
        if mode not in get_args(RunMode):
            raise ValueError(f"Unknown run mode: {mode}")
        deterministic = mode == "deterministic_only"
        if deterministic and self.audit.back_translation.backend is not None:
            raise ValueError("Deterministic mode requires an audit without a model")
        rounds = 0 if deterministic else 1 if mode == "baseline" else self.config.max_rounds
        primary = self.router.l1_backend if mode == "full_routed" else self.backend
        if not deterministic and (primary is None or (mode == "full_routed" and self.router.l2_backend is None)):
            raise ValueError(f"Model backends are required for {mode}")
        key = [2, problem.problem_id, mode, None if deterministic else primary.cache_identity, seed,
               self.config.lean_mode, self.config.ssh_host, self.config.lean_project_dir,
               self.config.timeout_seconds]
        fingerprint_source = problem.lean_source
        if mode in {"tree_audited", "full_routed", "deterministic_only"}:
            reviewer = self.audit.back_translation.backend
            key += [self.config.stagnation_threshold, self.config.branch_budget,
                    reviewer.cache_identity if reviewer is not None else None]
            fingerprint_source = json.dumps([
                problem.lean_source, problem.theorem_name, problem.natural_language_statement,
            ], ensure_ascii=False)
        if mode == "full_routed":
            key += [self.router.l2_backend.cache_identity, self.config.escalate_after_rounds,
                    self.config.token_prices_per_million, self.router.retriever.cache_identity,
                    self.config.ssh_host, self.config.lean_project_dir]
        digest = hashlib.sha256(json.dumps(key, sort_keys=True).encode()).hexdigest()
        path = self.config.cache_dir / f"{problem.problem_id}-{digest}.json"
        fingerprint = hashlib.sha256(fingerprint_source.encode()).hexdigest()
        cached = self._load(path, fingerprint, rounds)
        if cached is not None and (
            cached.status in {"proved", "falsified"}
            or (deterministic and cached.l0_attempt is not None)
            or (not deterministic and len(cached.attempts) == rounds)
            or (cached.proof_tree is not None and cached.proof_tree.active_node is None)
        ):
            return cached, True

        result = cached or ProblemRunResult(problem_id=problem.problem_id, mode=mode,
                                            model="lean-tactics" if deterministic else primary.model,
                                            seed=seed, attempts=[])
        if mode in {"full_routed", "deterministic_only"}:
            self.router.run(problem, seed, result, lambda: self._save(path, fingerprint, result))
            return result, False
        if mode == "tree_audited":
            self._run_tree(problem, seed, rounds, result, path, fingerprint)
            return result, False

        for number in range(len(result.attempts) + 1, rounds + 1):
            previous = result.attempts[-1] if result.attempts else None
            response = self.backend.generate(_prompt(problem, previous), seed=seed)
            attempt = AttemptRecord(round_number=number, response=response)
            try:
                attempt.lean_source = problem.with_proof(tactic_body(response.text))
            except ValueError as exc:
                attempt.format_error = str(exc)
            if attempt.lean_source is not None:
                started = perf_counter()
                try:
                    attempt.check = self.verifier.check(attempt.lean_source, problem.theorem_name)
                except LeanTimeoutError as exc:
                    attempt.check = LeanCheckResult(
                        returncode=124, elapsed_seconds=perf_counter() - started,
                        diagnostics=[LeanDiagnostic(severity="error", message=str(exc))],
                    )
            result.attempts.append(attempt)
            self._save(path, fingerprint, result)
            if result.proved:
                break
        return result, False

    def _run_tree(self, problem: ProblemSpec, seed: int, rounds: int, result: ProblemRunResult,
                  path: Path, fingerprint: str) -> None:
        tree = result.proof_tree or ProofTree()
        result.proof_tree = tree
        detector = StagnationDetector(self.config.stagnation_threshold, self.config.branch_budget)
        full_history_chars = len(_prompt(problem, None)) + sum(
            len(_feedback_prompt(attempt)) for attempt in result.attempts
        )
        for number in range(len(result.attempts) + 1, rounds + 1):
            if tree.active_node is None:
                break
            parent = tree.nodes[tree.active_node]
            prompt = build_compressed_prompt(problem, tree, parent)
            response = self.backend.generate(prompt, seed=seed)
            attempt = AttemptRecord(
                round_number=number, response=response,
                prompt_metrics=PromptMetrics.measure(prompt, full_history_chars),
            )
            try:
                attempt.lean_source = candidate_source(problem, tactic_body(response.text))
            except ValueError as exc:
                attempt.format_error = str(exc)
            if attempt.lean_source is not None:
                source, attempt.audit = self.audit.prepare(problem, attempt.lean_source)
                if source is not None:
                    started = perf_counter()
                    try:
                        attempt.check = self.verifier.check(source, problem.theorem_name)
                    except LeanTimeoutError as exc:
                        attempt.check = LeanCheckResult(
                            returncode=124, elapsed_seconds=perf_counter() - started,
                            diagnostics=[LeanDiagnostic(severity="error", message=str(exc))],
                        )
                    self.audit.finish(problem, attempt.audit, attempt.check, seed=seed)
            tree.record(parent, attempt, detector)
            result.attempts.append(attempt)
            self._save(path, fingerprint, result)
            if result.proved:
                break
            full_history_chars += len(_feedback_prompt(attempt))

    @staticmethod
    def _load(path: Path, fingerprint: str, rounds: int) -> ProblemRunResult | None:
        try:
            cached = json.loads(path.read_text(encoding="utf-8"))
            if cached["schema_version"] == 1 and cached["source_sha256"] == fingerprint:
                result = ProblemRunResult.model_validate(cached["result"])
                if len(result.attempts) <= rounds:
                    return result
        except (FileNotFoundError, ValueError, KeyError, TypeError):
            pass
        return None

    @staticmethod
    def _save(path: Path, fingerprint: str, result: ProblemRunResult) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        data = {
            "schema_version": 1,
            "source_sha256": fingerprint,
            "result": result.model_dump(mode="json"),
        }
        with NamedTemporaryFile(dir=path.parent, suffix=".tmp", delete=False) as temporary:
            temporary_path = Path(temporary.name)
        try:
            temporary_path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            os.replace(temporary_path, path)
        finally:
            temporary_path.unlink(missing_ok=True)
