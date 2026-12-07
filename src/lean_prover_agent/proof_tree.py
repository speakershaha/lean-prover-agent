from __future__ import annotations

import hashlib
import re
from typing import TYPE_CHECKING, Literal

from pydantic import BaseModel, Field

from .audit import formal_statement

if TYPE_CHECKING:
    from .models import AttemptRecord, LeanCheckResult, ProblemSpec


ErrorCategory = Literal[
    "unknown_identifier", "type_mismatch", "tactic_failed", "unsolved_goals",
    "syntax_error", "audit_violation", "timeout", "falsified_lemma",
]
StagnationReason = Literal["repeated_goal", "stagnant_error", "branch_budget", "falsified_lemma"]
_LOCATION = re.compile(r"^(?:.*?\.lean:)?\d+:\d+:\s*")
_IDENTIFIER = r"[^\W\d][\w'✝₀-₉]*"
_NAME = re.compile(rf"(?:{_IDENTIFIER}|\?[\w'✝]+)(?:\.[\w'✝]+)*|«[^»]+»")
_GOAL_TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|' + _NAME.pattern + r"|\d+|\S")
_TEMPORARY = re.compile(r"\?(?:m|u)\.\d+|(?:_uniq|_fresh)(?:[._]\d+)+|\w*✝[\w✝]*")
_BINDINGS = re.compile(r"^([^:]+?)\s+:\s+(.+)$")
_CASENAME = re.compile(r"^case\s+\S+\s*$")
_MAX_LOCAL_FAILURES = 4


def _normalize_goal(state: str) -> str:
    local_names: dict[str, str] = {}
    generated_names: dict[str, str] = {}

    def normalize_term(term: str) -> str:
        values = []
        for match in _GOAL_TOKEN.finditer(term):
            token = match[0]
            value = local_names.get(token, token)
            if value == token and _TEMPORARY.fullmatch(token):
                value = generated_names.setdefault(token, f"?g{len(generated_names)}")
            values.append(value)
        return " ".join(values)

    lines = []
    in_target = False
    for raw_line in state.splitlines():
        line = _LOCATION.sub("", raw_line.strip())
        if not line or _CASENAME.fullmatch(line):
            continue
        if line.startswith("⊢"):
            in_target = True
        binding = _BINDINGS.fullmatch(line) if not in_target else None
        names = binding[1].split() if binding else []
        if binding and all(_NAME.fullmatch(name) for name in names):
            value = normalize_term(binding[2])
            for name in names:
                local_names[name] = f"@{len(local_names)}"
            line = f"{' '.join(local_names[name] for name in names)} : {value}"
        else:
            line = normalize_term(line)
        lines.append(line)
    return "\n".join(lines)


def _goal_states(goals: list[str]) -> list[str]:
    states = []
    for goal in goals:
        parts = re.split(r"\n[ \t]*\n", goal)
        state = ""
        for part in parts:
            if re.search(r"(?m)^\s*⊢", state) and re.search(r"(?m)^\s*⊢", part):
                states.append(state)
                state = part
            else:
                state = f"{state}\n\n{part}" if state else part
        states.append(state)
    return states


def goal_signature(goals: list[str]) -> str | None:
    normalized = [_normalize_goal(state) for state in _goal_states(goals)]
    if not any(normalized):
        return None
    return hashlib.sha256("\0".join(normalized).encode()).hexdigest()


class ProofNode(BaseModel):
    node_id: int
    parent_id: int | None
    depth: int
    candidate_code: str | None = None
    approach: str = ""
    goal_signature: str | None = None
    goal_count: int = 0
    goals: str = ""
    diagnostic: str = ""
    error_category: ErrorCategory | None = None
    failed_attempts: int = 0
    local_failures: list[str] = Field(default_factory=list)
    status: Literal["open", "expanded", "pruned", "solved"] = "open"


class BacktrackEvent(BaseModel):
    round_number: int
    from_node: int
    to_node: int | None
    reason: StagnationReason
    pruned_nodes: list[int]
    avoid: str


class ProofTree(BaseModel):
    nodes: list[ProofNode] = Field(
        default_factory=lambda: [ProofNode(node_id=0, parent_id=None, depth=0)]
    )
    active_node: int | None = 0
    backtrack_events: list[BacktrackEvent] = Field(default_factory=list)
    pruned_nodes: list[int] = Field(default_factory=list)

    def ancestors(self, node: ProofNode) -> list[ProofNode]:
        path = []
        while node.parent_id is not None:
            node = self.nodes[node.parent_id]
            path.append(node)
        return path

    def backtrack(self, node: ProofNode, reason: StagnationReason, budget: int,
                  round_number: int, avoid: str) -> None:
        pruned = [node.node_id]
        node.status = "pruned"
        self.active_node = None
        for ancestor in self.ancestors(node):
            if ancestor.failed_attempts < budget:
                ancestor.status = "open"
                self.active_node = ancestor.node_id
                break
            ancestor.status = "pruned"
            pruned.append(ancestor.node_id)
        self.pruned_nodes.extend(pruned)
        self.backtrack_events.append(BacktrackEvent(
            round_number=round_number, from_node=node.node_id, to_node=self.active_node,
            reason=reason, pruned_nodes=pruned, avoid=avoid,
        ))

    def record(self, parent: ProofNode, attempt: AttemptRecord, detector: StagnationDetector) -> None:
        category, diagnostic = _feedback(attempt)
        check = attempt.check
        goals = _reported_goals(check) if check else []
        approach = " ".join(attempt.response.text.split())[:160] or "(empty response)"
        node = ProofNode(
            node_id=len(self.nodes), parent_id=parent.node_id, depth=parent.depth + 1,
            candidate_code=attempt.lean_source or attempt.response.text,
            approach=approach,
            goal_signature=goal_signature(goals),
            goal_count=sum(len(re.findall(r"(?m)^\s*⊢", goal)) or 1 for goal in goals),
            goals="\n\n".join(goals)[:1_500], diagnostic=diagnostic,
            error_category=category, status="solved" if category is None else "open",
        )
        self.nodes.append(node)
        parent.status = "expanded"
        self.active_node = node.node_id
        attempt.proof_node_id = node.node_id
        if category is None:
            return
        parent.failed_attempts += 1
        summary = f"{approach} → {diagnostic[:240]}"
        if summary not in parent.local_failures:
            parent.local_failures.append(summary)
        reason = ("falsified_lemma" if category == "falsified_lemma"
                  else detector.detect(node, self.ancestors(node)))
        if reason:
            self.backtrack(node, reason, detector.branch_budget, attempt.round_number, summary)


class StagnationDetector:
    def __init__(self, error_threshold: int = 3, branch_budget: int = 3):
        self.error_threshold = error_threshold
        self.branch_budget = branch_budget

    def detect(self, node: ProofNode, ancestors: list[ProofNode]) -> StagnationReason | None:
        if node.goal_signature and any(
            ancestor.goal_signature == node.goal_signature for ancestor in ancestors
        ):
            return "repeated_goal"
        if ancestors and ancestors[0].failed_attempts >= self.branch_budget:
            return "branch_budget"
        consecutive = 1
        previous = node
        for ancestor in ancestors:
            if ancestor.error_category != node.error_category:
                break
            if 0 < previous.goal_count < ancestor.goal_count:
                break
            consecutive += 1
            previous = ancestor
        if node.error_category and consecutive >= self.error_threshold:
            return "stagnant_error"
        return None


def _reported_goals(check: LeanCheckResult) -> list[str]:
    if check.goals:
        return check.goals
    goals = []
    for diagnostic in check.diagnostics:
        _, separator, details = diagnostic.message.partition("\n\n")
        if separator and diagnostic.severity == "error" and re.search(r"(?m)^\s*⊢", details):
            goals.append(details.strip())
    return goals


def _feedback(attempt: AttemptRecord) -> tuple[ErrorCategory | None, str]:
    if attempt.falsification and attempt.falsification.status == "counterexample_found":
        report = attempt.falsification
        return "falsified_lemma", (
            "False intermediate lemma: " + ", ".join(report.pruned_lemmas)
            + "\nCounterexample: " + repr(report.counterexample)
        )
    if attempt.format_error:
        return "syntax_error", attempt.format_error[:500]
    audit = attempt.audit
    if audit and audit.passed:
        return None, ""
    if audit and (not audit.static_checks_passed or audit.compiled):
        return "audit_violation", "; ".join(audit.violations)[:500]
    check = attempt.check
    if check is None:
        return "tactic_failed", "No Lean result"
    messages = [diagnostic.message for diagnostic in check.diagnostics if diagnostic.severity == "error"]
    message = messages[0].strip() if messages else check.raw_output.strip()
    first_line = message.splitlines()[0] if message else "Lean compilation failed"
    lowered = first_line.lower()
    if "timeout" in lowered or "timed out" in lowered:
        return "timeout", first_line[:500]
    if "unknown identifier" in lowered or "unknown constant" in lowered:
        return "unknown_identifier", first_line[:500]
    if "type mismatch" in lowered or "application type mismatch" in lowered:
        return "type_mismatch", "\n".join(message.splitlines()[:8])[:500]
    if any(phrase in lowered for phrase in ("unexpected token", "expected token", "unexpected end")):
        return "syntax_error", first_line[:500]
    if "unsolved goals" in lowered:
        return "unsolved_goals", first_line[:500]
    return "tactic_failed", first_line[:500]


class PromptMetrics(BaseModel):
    prompt_chars: int
    estimated_prompt_tokens: int
    full_history_prompt_chars: int
    estimated_full_history_prompt_tokens: int
    prompt_chars_saved: int
    estimated_prompt_tokens_saved: int

    @classmethod
    def measure(cls, prompt: str, full_history_chars: int) -> PromptMetrics:
        chars = len(prompt)
        tokens = (chars + 3) // 4
        full_tokens = (full_history_chars + 3) // 4
        return cls(
            prompt_chars=chars, estimated_prompt_tokens=tokens,
            full_history_prompt_chars=full_history_chars, estimated_full_history_prompt_tokens=full_tokens,
            prompt_chars_saved=full_history_chars - chars,
            estimated_prompt_tokens_saved=full_tokens - tokens,
        )


def build_compressed_prompt(problem: ProblemSpec, tree: ProofTree, node: ProofNode) -> str:
    parts = [
        "Return only a Lean 4 tactic body. Prove this exact statement without sorry, admit, or extra axioms.",
        "Target statement:\n" + formal_statement(problem),
    ]
    if node.goals:
        parts.append("Current Lean goals:\n" + node.goals)
    if node.diagnostic:
        parts.append("Core Lean or audit feedback:\n" + node.diagnostic)
    if node.approach:
        parts.append("Candidate that produced this state:\n" + node.approach)
    if node.local_failures:
        parts.append("Failed approaches at this state:\n" + "\n".join(node.local_failures[-_MAX_LOCAL_FAILURES:]))
    if tree.backtrack_events:
        event = tree.backtrack_events[-1]
        if event.to_node == node.node_id:
            parts.append(f"Backtracked ({event.reason}). Try a different strategy. Avoid:\n{event.avoid}")
    return "\n\n".join(parts)
