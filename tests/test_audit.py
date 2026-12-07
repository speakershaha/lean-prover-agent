import pytest

from lean_prover_agent.audit import (
    AuditHarness,
    BackTranslationAuditor,
    verify_axioms,
    verify_statement_integrity,
)
from lean_prover_agent.llm_backend import MockLLMBackend
from lean_prover_agent.models import LeanCheckResult, ProblemSpec


@pytest.fixture
def problem():
    return ProblemSpec(
        problem_id="audit", title="Identity", difficulty="easy", topic="logic",
        theorem_name="Test.identity",
        natural_language_statement="Every element of every type equals itself.",
        lean_source="import Mathlib\n\ntheorem Test.identity.{u} {α : Type u} (x : α) : x = x := by sorry",
    )


@pytest.mark.parametrize(("old", "new", "violation"), [
    ("x = x", "True", "Declaration signature"),
    ("(x : α) :", "(x : α) (h : True) :", "Declaration signature"),
    ("{α : Type u}", "{α : Prop}", "Declaration signature"),
    ("Test.identity", "Test.other", "Declaration signature"),
    ("\ntheorem", "\naxiom fake : False\ntheorem", "Forbidden Lean construct: axiom"),
    ("\ntheorem", "\nopaque fake : True := trivial\ntheorem", "Forbidden Lean construct: opaque"),
    ("\ntheorem", "\nunsafe def fake := True\ntheorem", "Forbidden Lean construct: unsafe"),
    ("\ntheorem", "\n@[implemented_by alternative]\ntheorem", "Forbidden Lean construct: implemented_by"),
    ("\ntheorem", "\nset_option checkBinderAnnotations false\ntheorem", "set_option ... false"),
    ("by rfl", "by sorry", "Forbidden Lean construct: sorry"),
    ("by rfl", "by admit", "Forbidden Lean construct: admit"),
    ("by rfl", "by native_decide", "Forbidden Lean construct: native_decide"),
    ("by rfl", "by rfl\nnamespace Other\ntheorem identity : True := trivial", "escapes"),
    ("by rfl", "by\n  rfl\n  theorem identity : True := trivial", "Additional theorem"),
    ("by rfl", "by\n  rfl\n#eval 1", "escapes"),
    ("by rfl", "by\n  exact eval% id rfl", "eval%"),
])
def test_rejects_statement_tampering_and_forbidden_constructs(problem, old, new, violation):
    honest = problem.lean_source.replace("by sorry", "by rfl")
    candidate = honest.replace(old, new)
    assert candidate != honest
    prepared, report = AuditHarness().prepare(problem, candidate)
    assert prepared is None and not report.passed
    assert any(violation in message for message in report.violations), report


def test_signature_accepts_comments_and_formatting_but_uses_trusted_header(problem):
    candidate = (
        "-- candidate comments before import\nimport Mathlib\n\n"
        "theorem  Test.identity.{u}   /- outer /- sorry -/ -/ {α:Type u}\n"
        "    (x:α)  : x=x := by\n"
        '  -- admit, axiom, native_decide\n'
        '  let note := "sorry"\n'
        "  rfl\n"
    )
    assert verify_statement_integrity(problem, candidate) == []
    source, report = AuditHarness().prepare(problem, candidate)
    assert report.statement_integrity and report.static_checks_passed
    assert source.startswith(problem.lean_source.removesuffix(" := by sorry"))


def test_signature_with_nested_assignment_in_result_type():
    problem = ProblemSpec(
        problem_id="nested", title="Nested assignment", difficulty="easy", topic="logic",
        theorem_name="nested",
        lean_source="theorem nested : (let q := True; q) := by sorry",
    )
    candidate = problem.lean_source.replace("by sorry", "by trivial")
    assert verify_statement_integrity(problem, candidate) == []
    assert verify_statement_integrity(problem, candidate.replace("q := True", "q := False"))


@pytest.mark.parametrize("axiom", ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "fake"])
def test_axiom_gate_fails_closed(axiom):
    check = LeanCheckResult(returncode=0, elapsed_seconds=0, axioms=["propext", axiom])
    assert verify_axioms(check) == [f"Forbidden axiom: {axiom}"]
    check.axioms = None
    assert verify_axioms(check)
    check.axioms = ["propext", "Classical.choice", "Quot.sound"]
    assert not verify_axioms(check)
    check.has_sorry = True
    assert verify_axioms(check)


def test_back_translation_is_optional_and_reviews_both_directions(problem):
    def reply(prompt, seed):
        assert seed == 13 and "both directions" in prompt
        assert problem.natural_language_statement in prompt
        assert "(x : α) : x = x" in prompt
        return '{"equivalent":false,"risk_flags":["quantifier order"]}'

    candidate = problem.lean_source.replace("by sorry", "by rfl")
    clean = LeanCheckResult(returncode=0, elapsed_seconds=0, axioms=[])
    offline = AuditHarness(BackTranslationAuditor())
    _, report = offline.prepare(problem, candidate)
    offline.finish(problem, report, clean)
    assert report.passed and report.back_translation is None

    auditor = AuditHarness(BackTranslationAuditor(MockLLMBackend(reply)))
    _, rejected = auditor.prepare(problem, candidate)
    auditor.finish(problem, rejected, clean, seed=13)
    assert rejected.back_translation is not None
    assert rejected.back_translation.risk_flags == ["quantifier order"]
    assert rejected.axioms_passed and not rejected.passed
    assert rejected.model_dump()["passed"] is False


@pytest.mark.parametrize(("output", "equivalent"), [
    ('{"equivalent":true,"risk_flags":[]}', True),
    ('{"equivalent":"true","risk_flags":[]}', False),
    ('{"equivalent":true}', False),
])
def test_back_translation_validates_structured_response(output, equivalent):
    result = BackTranslationAuditor(MockLLMBackend(lambda *_: output)).review("Truth", "theorem p : True")
    assert result is not None and result.equivalent is equivalent
