import sys
from fractions import Fraction

import pytest

from lean_prover_agent.falsifier import (
    extract_intermediate_lemmas,
    falsify_intermediate_lemmas,
    falsify_lean,
    run_sandboxed_script,
)


@pytest.mark.parametrize(("statement", "method", "invalid"), [
    ("theorem euler (n : ℕ) : Nat.Prime (n^2 + n + 41) := by sorry",
     "sympy_sampler", lambda v: (v["n"] ** 2 + v["n"] + 41) % 41 == 0 and v["n"] > 0),
    ("lemma square (x : ℝ) : x^2 > x := by sorry",
     "z3", lambda v: Fraction(v["x"]) ** 2 <= Fraction(v["x"])),
    ("theorem expand (a b : Int) : (a+b)^2 = a^2 + b^2 := by sorry",
     "z3", lambda v: (v["a"] + v["b"]) ** 2 != v["a"] ** 2 + v["b"] ** 2),
    ("theorem divisible : ∀ (n : Nat), n > 0 → (2 ∣ n) := by sorry",
     "z3", lambda v: v["n"] > 0 and v["n"] % 2 != 0),
    ("theorem remainder (x : ℤ) (h : x < 0) : x % -2 = 0 := by sorry",
     "z3", lambda v: v["x"] < 0 and v["x"] % 2 != 0),
    ("theorem interval (x : Real) : 0 < x → x < 1 → x^2 ≥ x := by sorry",
     "z3", lambda v: 0 < Fraction(v["x"]) < 1),
])
def test_real_counterexamples(statement, method, invalid):
    report = falsify_lean(statement)
    assert report.status == "counterexample_found"
    assert report.method == method
    assert invalid(report.counterexample)
    assert report.elapsed_s < 3


@pytest.mark.parametrize("statement", [
    "lemma truncation (n : ℕ) : n - (n+1) = 0 := by sorry",
    "theorem modulo (n : ℤ) : n % 0 = n := by sorry",
    "theorem positivity (n : ℕ) (h : 2 < n) : n > 0 := by sorry",
    "theorem bound : ∀ n : Nat, n * (n + 1) ≥ n := by sorry",
    "theorem parens (n : Nat) : (n > 2 → n ≥ 3) := by sorry",
    "theorem signed (x : Real) : -x^2 ≤ 0 := by sorry",
])
def test_valid_statements_pass(statement):
    assert falsify_lean(statement).status == "smt_valid"


@pytest.mark.parametrize("statement", [
    "theorem unknown (n : Nat) : Even n := by sorry",
    "theorem mixed (n : Nat) (x : Real) : n + x = 0 := by sorry",
    "theorem mixedCast (n : Nat) : (n : Real) = 0 := by sorry",
    "local notation \"Nat\" => Int\ntheorem shadow (n : Nat) : n ≥ 0 := by sorry",
    "theorem malformed (n : Nat) : n < 0 /- unterminated",
])
def test_unsupported_source_passes_to_lean(statement):
    assert falsify_lean(statement).status == "untranslatable"


def test_extract_and_prune_intermediate_lemmas():
    source = """import Mathlib

theorem outer (n : ℕ) (h : n > 0) : n = n := by
  -- have ignored : n < n := by trivial
  have good : n + 1 > n := by omega
  have bad :
      n + 1 = n := by rfl
  rfl
"""
    assert extract_intermediate_lemmas(source) == ["have good : n + 1 > n", "have bad :\n      n + 1 = n"]
    report = falsify_intermediate_lemmas(source)
    assert report.status == "counterexample_found"
    assert report.counterexample["n"] > 0
    assert report.pruned_lemmas == ["have bad :\n      n + 1 = n"]
    standalone = "lemma matrixClaim (s : Finset ℕ) : s = s := by rfl"
    assert extract_intermediate_lemmas(standalone) == [standalone.partition(" :=")[0]]


def test_intermediate_hypotheses_are_respected():
    assert falsify_intermediate_lemmas("""theorem target (n : Nat) (h : n = 0) : n = n := by
  have h0 : n = 0 := h
  rfl
""") is None


def test_intermediate_after_initial_intros_keeps_renamed_assumptions():
    source = """theorem target : ∀ n : Nat, n > 2 → n > 0 := by
  intro k hk
  have bad : k < 2 := by omega
  omega
"""
    report = falsify_intermediate_lemmas(source)
    assert report.counterexample["k"] > 2
    assert falsify_intermediate_lemmas("""theorem target (n : Nat) : n = n := by
  by_cases h : n = 0
  · have h0 : n = 0 := h
    rfl
  · rfl
""") is None


@pytest.mark.skipif(sys.platform != "linux", reason="The isolated script worker uses Linux seccomp")
def test_script_isolation_and_json_witness(tmp_path):
    marker = tmp_path / "forbidden"
    script = f"""
try:
    open({str(marker)!r}, 'w')
    raise AssertionError('opened file')
except PermissionError:
    pass
import os, socket
try:
    socket.socket()
    raise AssertionError('opened socket')
except PermissionError:
    pass
try:
    os.fork()
    raise AssertionError('forked')
except PermissionError:
    pass
assert sympy.Matrix([[1, 2], [2, 4]]).det() == 0
print('COUNTEREXAMPLE: {{"matrix": [[1, 2], [2, 4]]}}')
"""
    report = run_sandboxed_script(script, timeout_seconds=4)
    assert report.status == "counterexample_found"
    assert report.counterexample == {"matrix": [[1, 2], [2, 4]]}
    assert not marker.exists()


@pytest.mark.skipif(sys.platform != "linux", reason="The isolated script worker uses Linux seccomp")
def test_script_timeout_and_invalid_output():
    assert run_sandboxed_script("while True: pass", timeout_seconds=0.8).status == "timeout"
    assert run_sandboxed_script("print('COUNTEREXAMPLE: {bad json}')").status == "untranslatable"
