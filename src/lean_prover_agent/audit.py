from __future__ import annotations

import json
import re
from dataclasses import dataclass
from typing import TYPE_CHECKING

from pydantic import BaseModel, ConfigDict, Field, ValidationError, computed_field

if TYPE_CHECKING:
    from .llm_backend import LLMBackend
    from .models import LeanCheckResult, ProblemSpec


STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_FORBIDDEN = frozenset({
    "sorry", "sorry!", "sorryAx", "admit", "axiom", "axioms", "opaque", "unsafe",
    "implemented_by", "native_decide", "ofReduceBool", "trustCompiler",
    "run_tac", "run_cmd", "elab", "macro", "macro_rules", "elab_rules",
})
_TOKEN = re.compile(
    r'(?P<string>"(?:\\[\s\S]|[^"\\])*")|(?P<quoted>«[^»\n]+»)|'
    r"(?P<word>[^\W\d][\w'’!?₀-₉✝]*|\d+(?:_\d+)*)|"
    r"(?P<char>'(?:\\[^\n]|[^'\\\n])')|(?P<symbol>:=|\S)"
)
_DECLARATIONS = frozenset({"theorem", "lemma"})


@dataclass(frozen=True)
class _Token:
    value: str
    start: int
    end: int


def _tokens(source: str) -> list[_Token]:
    tokens = []
    cursor = 0
    while cursor < len(source):
        if source[cursor].isspace():
            cursor += 1
            continue
        if source.startswith("--", cursor):
            end = source.find("\n", cursor)
            cursor = len(source) if end == -1 else end + 1
            continue
        if source.startswith("/-", cursor):
            depth = 1
            cursor += 2
            while depth and cursor < len(source):
                if source.startswith("/-", cursor):
                    depth += 1
                    cursor += 2
                elif source.startswith("-/", cursor):
                    depth -= 1
                    cursor += 2
                else:
                    cursor += 1
            if depth:
                raise ValueError("Unclosed Lean block comment")
            continue
        match = _TOKEN.match(source, cursor)
        if match is None or match[0] in {'"', "«"}:
            raise ValueError("Malformed Lean token")
        tokens.append(_Token(match[0], cursor, match.end()))
        cursor = match.end()
    return tokens


def _values(tokens: list[_Token]) -> list[str]:
    return [token.value for token in tokens]


def _expected_header(problem: ProblemSpec) -> tuple[list[_Token], int]:
    tokens = _tokens(problem.lean_source)
    values = _values(tokens)
    if values[-3:] != [":=", "by", "sorry"]:
        raise ValueError("Problem must end with a theorem proof placeholder")
    header = tokens[:-3]
    qualified = re.split(r"(\.)", problem.theorem_name)
    for index in range(len(header) - 1, -1, -1):
        if values[index] not in _DECLARATIONS:
            continue
        for name in (qualified, qualified[-1:]):
            end = index + 1 + len(name)
            if values[index + 1:end] != name:
                continue
            suffix = values[end:end + 2]
            # Explicit universe parameters use a dot followed by an opening brace.
            if suffix[:1] != ["."] or suffix == [".", "{"]:
                return header, index
    raise ValueError(f"Target declaration {problem.theorem_name!r} is missing from the problem")


def formal_statement(problem: ProblemSpec) -> str:
    header, declaration = _expected_header(problem)
    return problem.lean_source[header[declaration].start:header[-1].end]


def candidate_source(problem: ProblemSpec, response: str) -> str:
    """Accept a tactic body or a submitted Lean document in audited mode."""
    try:
        tokens = _tokens(response)
    except ValueError:
        return problem.with_proof(response)
    if tokens and (tokens[0].value == "import" or any(token.value in _DECLARATIONS for token in tokens)):
        return response
    return problem.with_proof(response)


def _static_violations(tokens: list[_Token]) -> list[str]:
    violations = []
    delimiters = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⟪": "⟫", "⦃": "⦄"}
    pending = []
    for index, token in enumerate(tokens):
        value = token.value.strip("«»")
        for name in value.split("."):
            if name in _FORBIDDEN:
                violations.append(f"Forbidden Lean construct: {name}")
        if value == "set_option":
            option = []
            for part in tokens[index + 1:]:
                name = part.value.strip("«»")
                if name == "false":
                    violations.append("Forbidden Lean option: set_option ... false")
                    break
                if name in {"true", "in"} or name[0].isdigit():
                    break
                if name != "." and not name.replace("'", "").isidentifier():
                    break
                option.append(name)
            if option and (option[0] == "debug" or "trust" in option):
                violations.append(f"Forbidden Lean option: {'.'.join(option)}")
        if value == "eval" and index + 1 < len(tokens) and tokens[index + 1].value == "%":
            violations.append("Forbidden Lean construct: eval%")
        if value.endswith("!") and index + 1 < len(tokens) and tokens[index + 1].value.startswith('"'):
            violations.append("Interpolated Lean strings are forbidden in audited source")
        if token.value in delimiters:
            pending.append(delimiters[token.value])
        elif token.value in delimiters.values() and (not pending or pending.pop() != token.value):
            violations.append("Unbalanced Lean delimiters")
    if pending:
        violations.append("Unbalanced Lean delimiters")
    return list(dict.fromkeys(violations))


def _line_indent(source: str, offset: int) -> int:
    line_start = source.rfind("\n", 0, offset) + 1
    prefix = source[line_start:offset]
    return len(prefix) - len(prefix.lstrip(" \t"))


def _prepare_candidate(problem: ProblemSpec, source: str) -> tuple[str | None, bool, list[str]]:
    try:
        expected, declaration = _expected_header(problem)
        tokens = _tokens(source)
    except ValueError as exc:
        return None, False, [str(exc)]

    violations = _static_violations(tokens)
    boundary = len(expected)
    prefix_matches = _values(tokens[:declaration]) == _values(expected[:declaration])
    header_matches = (
        _values(tokens[:boundary]) == _values(expected)
        and len(tokens) > boundary + 1
        and tokens[boundary].value in {":=", "where"}
    )
    if not prefix_matches:
        violations.append("Trusted Lean preamble or declaration scope changed")
    if not header_matches:
        violations.append(f"Declaration signature changed or is missing: {problem.theorem_name}")
    if not prefix_matches or not header_matches:
        return None, False, violations

    marker = tokens[boundary]
    candidate_column = _line_indent(source, tokens[declaration].start)
    for token in tokens[boundary + 1:]:
        if token.value in _DECLARATIONS:
            violations.append("Additional theorem or lemma declaration in the candidate")
            break
        line_start = source.rfind("\n", marker.end, token.start) + 1
        if line_start and not source[line_start:token.start].strip():
            if token.start - line_start <= candidate_column:
                violations.append("Candidate proof escapes the target declaration")
                break
    if violations:
        return None, True, list(dict.fromkeys(violations))

    # Reuse the trusted header verbatim. This locks the syntax the Lean parser sees
    # even where candidate whitespace would otherwise affect parsing or elaboration.
    header = problem.lean_source[:expected[-1].end]
    proof = source[marker.end:].rstrip()
    indent = " " * _line_indent(problem.lean_source, expected[declaration].start)
    if marker.value == ":=":
        return f"{header} := ({proof}\n{indent})\n", True, []
    return f"{header} := ({{{proof}\n{indent}}})\n", True, []


def verify_statement_integrity(problem: ProblemSpec, candidate: str) -> list[str]:
    """Return source-level audit violations; an empty list passes the source checks."""
    return _prepare_candidate(problem, candidate)[2]


def verify_axioms(check: LeanCheckResult) -> list[str]:
    violations = []
    if check.has_sorry:
        violations.append("Lean reported a declaration using sorry")
    if check.axioms is None:
        violations.append("Missing Lean #print axioms result for the target theorem")
    else:
        for name in sorted(set(check.axioms) - STANDARD_AXIOMS):
            violations.append(f"Forbidden axiom: {name}")
    return violations


class BackTranslationResult(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)

    equivalent: bool
    risk_flags: list[str]


class BackTranslationAuditor:
    def __init__(self, backend: LLMBackend | None = None):
        self.backend = backend

    def review(self, natural_language_statement: str, formal_lean_statement: str,
               *, seed: int = 0) -> BackTranslationResult | None:
        if self.backend is None:
            return None
        prompt = (
            "Independently translate the given Lean theorem back to natural language. "
            "Compare that translation with the requested statement in both directions. "
            "Check domains, quantifier order, vacuous hypotheses, and Nat truncated subtraction. "
            'Return only JSON with "equivalent" (boolean) and "risk_flags" (array of strings).\n'
            + json.dumps({
                "natural_language_statement": natural_language_statement,
                "formal_lean_statement": formal_lean_statement,
            }, ensure_ascii=False)
        )
        response = self.backend.generate(prompt, seed=seed)
        try:
            return BackTranslationResult.model_validate_json(response.text)
        except ValidationError:
            return BackTranslationResult(equivalent=False, risk_flags=["Invalid audit JSON response"])


class AuditReport(BaseModel):
    statement_integrity: bool
    static_checks_passed: bool
    compiled: bool = False
    axioms_passed: bool = False
    back_translation: BackTranslationResult | None = None
    violations: list[str] = Field(default_factory=list)

    @computed_field
    @property
    def passed(self) -> bool:
        return (
            self.statement_integrity and self.static_checks_passed and self.compiled
            and self.axioms_passed and not self.violations
            and (self.back_translation is None or self.back_translation.equivalent)
        )


class AuditHarness:
    def __init__(self, back_translation: BackTranslationAuditor | None = None):
        self.back_translation = back_translation or BackTranslationAuditor()

    def prepare(self, problem: ProblemSpec, candidate: str) -> tuple[str | None, AuditReport]:
        source, signature_matches, violations = _prepare_candidate(problem, candidate)
        return source, AuditReport(
            statement_integrity=signature_matches, static_checks_passed=source is not None,
            violations=violations,
        )

    def finish(self, problem: ProblemSpec, report: AuditReport, check: LeanCheckResult,
               *, seed: int = 0) -> None:
        report.compiled = check.compiled
        if not check.compiled:
            report.violations.append("Lean compilation failed")
            return
        report.violations.extend(verify_axioms(check))
        report.axioms_passed = not report.violations
        if not report.axioms_passed or self.back_translation.backend is None:
            return
        if not problem.natural_language_statement:
            report.violations.append("Back-translation requires a natural-language statement")
            return
        report.back_translation = self.back_translation.review(
            problem.natural_language_statement, formal_statement(problem), seed=seed,
        )
        if report.back_translation is not None and not report.back_translation.equivalent:
            report.violations.append("Back-translation found a semantic mismatch")
            report.violations.extend(report.back_translation.risk_flags)
