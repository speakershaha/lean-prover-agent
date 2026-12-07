from textwrap import dedent, indent
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, computed_field, model_validator

from .audit import STANDARD_AXIOMS, AuditReport
from .falsifier import FalsificationReport
from .proof_tree import PromptMetrics, ProofTree

RunMode = Literal["baseline", "naive_loop", "tree_audited", "full_routed", "deterministic_only"]
SORRY_SUFFIX = " := by sorry"
THEOREM_NAME_PATTERN = r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$"


class ProblemSpec(BaseModel):
    model_config = ConfigDict(extra="forbid")

    problem_id: str = Field(pattern=r"^[a-z0-9][a-z0-9_-]*$")
    title: str = Field(min_length=1)
    difficulty: Literal["easy", "medium", "hard"]
    topic: str = Field(min_length=1)
    theorem_name: str = Field(pattern=THEOREM_NAME_PATTERN)
    lean_source: str
    source_note: str | None = None
    natural_language_statement: str | None = Field(default=None, min_length=1)

    @model_validator(mode="after")
    def check_skeleton(self) -> "ProblemSpec":
        if not self.lean_source.rstrip().endswith(SORRY_SUFFIX):
            raise ValueError("lean_source must end with ' := by sorry'")
        return self

    def with_proof(self, body: str) -> str:
        body = dedent(body.strip("\r\n")).strip("\n")
        if not body.strip():
            raise ValueError("Proof body is empty")
        header = self.lean_source.rstrip().removesuffix(SORRY_SUFFIX)
        return f"{header} := by\n{indent(body, '  ')}\n"


class LeanDiagnostic(BaseModel):
    severity: Literal["error", "warning", "information", "hint"]
    message: str
    file: str | None = None
    line: int | None = None
    column: int | None = None
    end_line: int | None = None
    end_column: int | None = None


class LeanCheckResult(BaseModel):
    returncode: int
    elapsed_seconds: float
    diagnostics: list[LeanDiagnostic] = Field(default_factory=list)
    goals: list[str] = Field(default_factory=list)
    has_sorry: bool = False
    axioms: list[str] | None = None
    raw_output: str = ""

    @property
    def compiled(self) -> bool:
        return self.returncode == 0 and all(d.severity != "error" for d in self.diagnostics)

    @property
    def verified(self) -> bool:
        return (
            self.compiled
            and not self.has_sorry
            and self.axioms is not None
            and set(self.axioms) <= STANDARD_AXIOMS
        )


class LLMResponse(BaseModel):
    text: str
    model: str
    elapsed_seconds: float
    prompt_tokens: int | None = None
    cached_input_tokens: int | None = None
    completion_tokens: int | None = None
    thinking_tokens: int | None = None
    total_tokens: int | None = None


class AttemptRecord(BaseModel):
    round_number: int
    response: LLMResponse
    lean_source: str | None = None
    check: LeanCheckResult | None = None
    format_error: str | None = None
    audit: AuditReport | None = None
    proof_node_id: int | None = None
    prompt_metrics: PromptMetrics | None = None
    tier: Literal["L0", "L1", "L2"] | None = None
    falsification: FalsificationReport | None = None


class TierTelemetry(BaseModel):
    l0_attempts: int = 0
    l1_calls: int = 0
    l2_calls: int = 0
    l1_tokens: int = 0
    l2_tokens: int = 0
    l1_usage_missing: int = 0
    l2_usage_missing: int = 0
    solved_at_tier: Literal["L0", "L1", "L2", "falsified", "unsolved"] = "unsolved"
    falsification_triggered: bool = False
    estimated_cost_usd: float = 0


class ProblemRunResult(BaseModel):
    problem_id: str
    mode: RunMode
    model: str
    seed: int
    attempts: list[AttemptRecord]
    proof_tree: ProofTree | None = None
    telemetry: TierTelemetry | None = None
    falsification: FalsificationReport | None = None
    l0_attempt: AttemptRecord | None = None

    @computed_field
    @property
    def status(self) -> Literal["proved", "falsified", "unsolved"]:
        if self.falsification and self.falsification.status == "counterexample_found":
            return "falsified"
        return "proved" if self.proved else "unsolved"

    @property
    def proved(self) -> bool:
        if self.mode in {"tree_audited", "full_routed", "deterministic_only"}:
            attempts = [self.l0_attempt, *self.attempts] if self.l0_attempt else self.attempts
            return any(
                attempt.check and attempt.check.verified and attempt.audit and attempt.audit.passed
                for attempt in attempts
            )
        return any(attempt.check and attempt.check.verified for attempt in self.attempts)
