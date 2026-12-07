import json
from types import SimpleNamespace

import pytest

from lean_prover_agent.config import AgentConfig
from lean_prover_agent.lean_backend import LeanBackendError, LeanVerifier, extract_goals, parse_axioms, parse_lean_output


def message(severity, data, line=4, column=12):
    return json.dumps({
        "severity": severity,
        "data": data,
        "fileName": "/tmp/Candidate.lean",
        "pos": {"line": line, "column": column},
        "endPos": {"line": line + 1, "column": 0},
    }, ensure_ascii=False)


def test_parse_exact_diagnostics_and_goals():
    output = "\n".join([
        "non-JSON log",
        message("error", "unsolved goals\ncase succ\nn : ℕ\n⊢ n = n"),
        message("information", "Goal State:\n⊢ True", 6, 0),
    ])
    failure, info = diagnostics = parse_lean_output(output)
    assert (failure.line, failure.column, failure.end_line, failure.end_column) == (4, 12, 5, 0)
    assert failure.severity == "error"
    assert failure.file == "/tmp/Candidate.lean"
    assert info.line == 6
    assert extract_goals(diagnostics) == ["case succ\nn : ℕ\n⊢ n = n", "⊢ True"]


@pytest.mark.parametrize(("axiom_message", "expected"), [
    ("'M.foo' does not depend on any axioms", []),
    ("'M.foo' depends on axioms: [propext,\n Classical.choice, Quot.sound]", [
        "propext", "Classical.choice", "Quot.sound",
    ]),
    ("'elsewhere' depends on axioms: [sorryAx]", None),
])
def test_parse_axioms(axiom_message, expected):
    assert parse_axioms(parse_lean_output(message("information", axiom_message)), "M.foo") == expected


@pytest.mark.parametrize(("lines", "has_sorry", "verified"), [
    ([("information", "'foo' does not depend on any axioms")], False, True),
    ([("information", "'foo' depends on axioms: [propext]")], False, True),
    ([("information", "'foo' depends on axioms: [customAxiom]")], False, False),
    ([("information", "'foo' depends on axioms: [sorryAx]")], True, False),
    ([("warning", "declaration uses 'sorry'"),
      ("information", "'foo' does not depend on any axioms")], True, False),
    ([], False, False),
])
def test_verification_and_sorry(monkeypatch, lines, has_sorry, verified):
    def compile_lean(args, **kwargs):
        assert args[:4] == ["ssh", "-o", "BatchMode=yes", "lean4-prover"]
        assert kwargs["input"] == "theorem foo : True := by\n  trivial -- ∀ n : ℕ, n ≤ n ∧ n ∣ n\n\n#print axioms foo\n".encode()
        assert "text" not in kwargs and "encoding" not in kwargs
        output = "\n".join(message(*line, line=4) for line in lines)
        return SimpleNamespace(returncode=0, stdout=output.encode(), stderr=b"")

    monkeypatch.setattr("lean_prover_agent.lean_backend.subprocess.run", compile_lean)
    result = LeanVerifier(AgentConfig()).check("theorem foo : True := by\r\n  trivial -- ∀ n : ℕ, n ≤ n ∧ n ∣ n", "foo")
    assert result.compiled
    assert result.has_sorry is has_sorry
    assert result.verified is verified


def test_axiom_report_must_come_from_verifier_command():
    output = "\n".join([
        message("information", "'foo' depends on axioms: [customAxiom]", 7, 0),
        message("information", "'foo' does not depend on any axioms", 8, 0),
    ])
    assert parse_axioms(parse_lean_output(output), "foo", command_line=7) == ["customAxiom"]
    assert parse_axioms(parse_lean_output(output), "foo", command_line=6) is None


def test_transport_retry_and_failure(monkeypatch):
    calls = []

    def disconnected(*args, **kwargs):
        calls.append(args)
        return SimpleNamespace(returncode=255, stdout=b"", stderr=b"connection failed")

    monkeypatch.setattr("lean_prover_agent.lean_backend.subprocess.run", disconnected)
    with pytest.raises(LeanBackendError, match="connection failed"):
        LeanVerifier(AgentConfig(max_retries=1)).check("#check Nat")
    assert len(calls) == 2
