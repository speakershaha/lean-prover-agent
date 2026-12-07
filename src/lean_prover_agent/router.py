"""Route audited proof attempts across deterministic tactics and two backends."""

from __future__ import annotations

import re
import subprocess
from collections.abc import Callable, Mapping
from time import perf_counter

from .audit import AuditHarness, _tokens, candidate_source, formal_statement
from .config import AgentConfig
from .falsifier import falsify_intermediate_lemmas, falsify_lean
from .lean_backend import LeanTimeoutError, LeanVerifier, _command
from .llm_backend import LLMBackend
from .models import (AttemptRecord, LeanCheckResult, LeanDiagnostic, LLMResponse,
                     ProblemRunResult, ProblemSpec, TierTelemetry)
from .proof_tree import PromptMetrics, ProofTree, StagnationDetector, build_compressed_prompt

_L0_TACTICS = (
    "rfl", "trivial", "omega", "ring", "linarith", "nlinarith", "norm_num", "simp", "decide",
    "positivity", "intro <;> omega", "ring_nf <;> linarith", "simp [even_iff_two_dvd] <;> omega",
    "aesop", "exact?",
)
_UNKNOWN = re.compile(r"unknown (?:identifier|constant)\s+[`'‘]?([\w.']+)", re.I)
_DECL = re.compile(r"\b(?:theorem|lemma|def|abbrev)\s+([\w.']+)")
_SEARCH = r"""
set -eu
cd -- "$1"
root=.lake/packages/mathlib/Mathlib
if [ ! -d "$root" ]; then root=Mathlib; fi
if [ -d "$root" ]; then
    rg --no-ignore --no-heading --no-filename --color never -m 6 -A 4 -g '*.lean' -- "$2" "$root" | head -n 120
fi
"""


def tactic_body(text: str) -> str:
    fenced = re.fullmatch(r"\s*```(?:lean4?|text)?[ \t]*\n(.*?)\n```\s*",
                          text.replace("\r\n", "\n"), re.S | re.I)
    return fenced[1] if fenced else text


def _l0_body(source: str) -> str:
    uses_mathlib_tactics = re.search(r"(?m)^\s*import\s+Mathlib(?:\.Tactic)?[ \t]*(?:--[^\n]*)?$", source)
    tactics = _L0_TACTICS if uses_mathlib_tactics else ("rfl", "trivial", "simp", "decide")
    return "first\n" + "\n".join(f"| ({tactic}; done)" for tactic in tactics)


def _fill_tactic_holes(source: str) -> str:
    tokens = _tokens(source)
    tactics = _l0_body(source).replace("\n", " ")
    for i in range(len(tokens) - 1, 0, -1):
        token = tokens[i]
        if token.value == "prover_hole" and tokens[i - 1].value == "by":
            source = source[:token.start] + "(" + tactics + ")" + source[token.end:]
    return source


class MathlibRetriever:
    def __init__(self, config: AgentConfig | None = None,
                 *, signatures: Mapping[str, str] | None = None, limit: int = 5):
        self.config = config
        self.signatures = dict(signatures or {})
        self.limit = limit

    @property
    def cache_identity(self) -> list:
        return [self.config.lean_mode if self.config else None, self.limit, sorted(self.signatures.items())]

    def search(self, identifier: str) -> list[str]:
        if not re.fullmatch(r"[\w.']{1,150}", identifier):
            return []
        wanted = identifier.split(".")[-1]
        if not wanted:
            return []
        words = wanted.split("_")
        prefixes = [word for word in words if len(word) >= 4]
        prefix = "_".join(words[:-1]) if len(words) > 2 else (prefixes[0] if prefixes else wanted)
        pattern = rf"(?i)\b(theorem|lemma|def|abbrev)\s+[\w.']*(?:{re.escape(wanted)}|{re.escape(prefix)}[\w']*)\b"
        candidates = dict(self.signatures)
        if self.config:
            command = _command(self.config, _SEARCH, self.config.lean_project_dir, pattern)
            try:
                match = subprocess.run(command, capture_output=True, encoding="utf-8", errors="replace",
                                       timeout=min(8, self.config.timeout_seconds), check=False)
                for block in match.stdout.split("\n--\n"):
                    declarations = list(_DECL.finditer(block))
                    for index, decl in enumerate(declarations):
                        stop = declarations[index + 1].start() if index + 1 < len(declarations) else len(block)
                        signature = block[decl.start():stop].partition(":=")[0].strip()
                        if ":" in signature:
                            candidates.setdefault(decl[1], " ".join(signature.split())[:360])
            except (OSError, subprocess.TimeoutExpired):
                pass
        ranked = []
        for name, signature in candidates.items():
            leaf = name.split(".")[-1]
            if leaf.casefold() == wanted.casefold():
                score = 3 if name == identifier else 2
            elif leaf.casefold().startswith(prefix.casefold()):
                score = 1
            else:
                continue
            ranked.append((-score, name, signature))
        return [signature[:360] for _, _, signature in sorted(ranked)[:self.limit]]

    def for_attempt(self, attempt: AttemptRecord | None) -> list[str]:
        if attempt is None or attempt.check is None:
            return []
        hints = []
        for diagnostic in attempt.check.diagnostics:
            for name in _UNKNOWN.findall(diagnostic.message):
                hints.extend(self.search(name.rstrip("'")))
        return list(dict.fromkeys(hints))[:self.limit]


class TieredProverRouter:
    def __init__(self, config: AgentConfig, verifier: LeanVerifier, audit: AuditHarness,
                 l1_backend: LLMBackend | None, l2_backend: LLMBackend | None,
                 retriever: MathlibRetriever | None = None):
        self.config = config
        self.verifier = verifier
        self.audit = audit
        self.l1_backend = l1_backend
        self.l2_backend = l2_backend
        self.retriever = retriever or MathlibRetriever(config)

    def _check(self, problem: ProblemSpec, attempt: AttemptRecord, seed: int) -> None:
        try:
            body = tactic_body(attempt.response.text)
            attempt.lean_source = candidate_source(problem, body)
        except ValueError as exc:
            attempt.format_error = str(exc)
            return
        source, attempt.audit = self.audit.prepare(problem, attempt.lean_source)
        if source is None:
            return
        if attempt.tier != "L0":
            attempt.falsification = falsify_intermediate_lemmas(attempt.lean_source, seed=seed)
            if attempt.falsification:
                return
            if "prover_hole" in attempt.lean_source:
                attempt.lean_source = _fill_tactic_holes(attempt.lean_source)
                source, attempt.audit = self.audit.prepare(problem, attempt.lean_source)
                if source is None:
                    return
        started = perf_counter()
        try:
            attempt.check = self.verifier.check(source, problem.theorem_name)
        except LeanTimeoutError as exc:
            attempt.check = LeanCheckResult(returncode=124, elapsed_seconds=perf_counter() - started,
                                            diagnostics=[LeanDiagnostic(severity="error", message=str(exc))])
        if attempt.tier != "L0" or self.audit.back_translation.backend is None:
            self.audit.finish(problem, attempt.audit, attempt.check, seed=seed)
        elif attempt.check.verified:
            attempt.audit.violations.append("Independent back-translation is required for this candidate")

    def _next_tier(self, result: ProblemRunResult, tree: ProofTree) -> str:
        previous = result.attempts[-1] if result.attempts else None
        if previous is None:
            return "L1"
        if tree.backtrack_events and tree.backtrack_events[-1].round_number == previous.round_number:
            return "L2"
        stalled = 0
        for attempt in reversed(result.attempts):
            if attempt.tier != "L1":
                break
            node = tree.nodes[attempt.proof_node_id]
            parent = tree.nodes[node.parent_id]
            if 0 < node.goal_count < parent.goal_count:
                break
            stalled += 1
        return "L2" if stalled >= self.config.escalate_after_rounds else "L1"

    def _measure(self, telemetry: TierTelemetry, attempt: AttemptRecord, backend: LLMBackend) -> None:
        response = attempt.response
        tokens = response.total_tokens
        if tokens is None and response.prompt_tokens is not None and response.completion_tokens is not None:
            tokens = response.prompt_tokens + response.completion_tokens + (response.thinking_tokens or 0)
        if attempt.tier == "L1":
            telemetry.l1_calls += 1
            telemetry.l1_tokens += tokens or 0
            telemetry.l1_usage_missing += tokens is None
        else:
            telemetry.l2_calls += 1
            telemetry.l2_tokens += tokens or 0
            telemetry.l2_usage_missing += tokens is None
        prices = self.config.token_prices_per_million
        rate = prices.get(response.model, prices.get(backend.model, prices.get(attempt.tier, 0)))
        telemetry.estimated_cost_usd += (tokens or 0) * rate / 1_000_000

    def run(self, problem: ProblemSpec, seed: int, result: ProblemRunResult,
            save: Callable[[], None]) -> None:
        telemetry = result.telemetry or TierTelemetry()
        result.telemetry = telemetry
        if result.falsification is None:
            result.falsification = falsify_lean(problem.lean_source, seed=seed)
            if result.status == "falsified":
                telemetry.falsification_triggered = True
                telemetry.solved_at_tier = "falsified"
                save()
                return
            save()
        tree = result.proof_tree or ProofTree()
        result.proof_tree = tree
        detector = StagnationDetector(self.config.stagnation_threshold, self.config.branch_budget)
        if result.l0_attempt is None:
            attempt = AttemptRecord(
                round_number=0, tier="L0", response=LLMResponse(
                    text=_l0_body(problem.lean_source), model="lean-tactics", elapsed_seconds=0, total_tokens=0,
                ),
            )
            self._check(problem, attempt, seed)
            telemetry.l0_attempts += int(attempt.check is not None)
            result.l0_attempt = attempt
            if result.proved:
                telemetry.solved_at_tier = "L0"
                save()
                return
            # Retain real L0 goals and diagnostics as the first repair input, without
            # counting the tactic suite as a model round or as model stagnation.
            root = tree.nodes[0]
            tree.record(root, attempt, StagnationDetector())
            root.failed_attempts = 0
            tree.nodes[attempt.proof_node_id].goal_signature = None
            save()

        if result.mode == "deterministic_only":
            return

        for number in range(len(result.attempts) + 1, self.config.max_rounds + 1):
            if tree.active_node is None:
                break
            parent = tree.nodes[tree.active_node]
            tier = self._next_tier(result, tree)
            backend = self.l2_backend if tier == "L2" else self.l1_backend
            previous = result.attempts[-1] if result.attempts else result.l0_attempt
            prompt = build_compressed_prompt(problem, tree, parent)
            if tier == "L2":
                prompt += ("\n\nReconsider the proof strategy. You may decompose the target into typed "
                           "'have' subgoals. Use 'by prover_hole' for a subgoal to delegate to Lean tactics.")
            if previous and previous.falsification:
                report = previous.falsification
                prompt += ("\n\nRejected intermediate statement:\n" + "\n".join(report.pruned_lemmas)
                           + "\nExact counterexample: " + repr(report.counterexample))
            hints = self.retriever.for_attempt(previous)
            if hints:
                prompt += "\n\nCandidate Mathlib signatures:\n" + "\n".join(hints)
            full_chars = len(formal_statement(problem)) + sum(
                len(item.response.text) + (len(item.check.raw_output) if item.check else 0)
                for item in [result.l0_attempt, *result.attempts]
            )
            attempt = AttemptRecord(
                round_number=number, tier=tier, response=backend.generate(prompt, seed=seed),
                prompt_metrics=PromptMetrics.measure(prompt, full_chars),
            )
            self._check(problem, attempt, seed)
            self._measure(telemetry, attempt, backend)
            tree.record(parent, attempt, detector)
            if tree.active_node is None and (tier == "L1" or attempt.falsification):
                # The branch budget may exhaust all ancestors just as L2 is due.
                # Replan once from the root using the recorded backtrack feedback.
                root = tree.nodes[0]
                root.status = "open"
                tree.active_node = root.node_id
                event = tree.backtrack_events[-1]
                event.to_node = root.node_id
                event.pruned_nodes.remove(root.node_id)
                tree.pruned_nodes.remove(root.node_id)
            result.attempts.append(attempt)
            if attempt.falsification:
                telemetry.falsification_triggered = True
            if result.proved:
                telemetry.solved_at_tier = tier
            save()
            if result.proved:
                break
