import os
from pathlib import Path

import pytest

from lean_prover_agent.config import AgentConfig
from lean_prover_agent.dataset import load_benchmark
from lean_prover_agent.lean_backend import LeanVerifier
from lean_prover_agent.llm_backend import MockLLMBackend
from lean_prover_agent.models import ProblemSpec
from lean_prover_agent.router import MathlibRetriever
from lean_prover_agent.runner import ProofRunner

pytestmark = pytest.mark.lean_integration
BENCH = Path(__file__).resolve().parents[1] / "benchmarks" / "smoke_5.json"
PROBLEMS = load_benchmark(BENCH)


@pytest.fixture(scope="module")
def verifier():
    mode = os.getenv("LEAN_TEST_MODE")
    if not mode:
        pytest.skip("Set LEAN_TEST_MODE to local or ssh to run Lean integration tests")
    defaults = AgentConfig()
    return LeanVerifier(AgentConfig(
        lean_mode=mode,
        ssh_host=os.getenv("LEAN_TEST_SSH_HOST", defaults.ssh_host),
        lean_project_dir=os.getenv("LEAN_TEST_PROJECT_DIR", defaults.lean_project_dir),
    ))


@pytest.mark.parametrize("problem", PROBLEMS, ids=lambda problem: problem.problem_id)
def test_smoke_skeleton_compiles(verifier, problem):
    result = verifier.check(problem.lean_source, problem.theorem_name)
    print(f"{problem.problem_id}: {result.elapsed_seconds:.3f}s")
    assert result.compiled, result.raw_output
    assert result.has_sorry
    assert result.axioms is not None and "sorryAx" in result.axioms, result.raw_output


@pytest.mark.parametrize(("problem", "proof"), list(zip(PROBLEMS, [
    "refine ⟨2 * n + 1, ?_⟩\nring",
    "ring",
    "nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]",
    "exact Finset.card_powersetCard _ _",
    "induction n with\n| zero => simp\n| succ n ih =>\n  rw [Finset.sum_range_succ, ih]\n  ring",
], strict=True)), ids=[problem.problem_id for problem in PROBLEMS])
def test_real_feedback_loop(verifier, tmp_path, problem, proof):
    prompts = []

    def reply(prompt, seed):
        prompts.append(prompt)
        if len(prompts) == 1:
            return "skip"
        assert "error at " in prompt
        assert "unsolved goals" in prompt
        assert "Unsolved goals:" in prompt
        assert "⊢" in prompt
        return proof

    config = verifier.config.model_copy(update={"cache_dir": tmp_path, "max_rounds": 2})
    runner = ProofRunner(config, verifier, MockLLMBackend(reply))
    result, cached = runner.run(problem, mode="naive_loop", seed=0)
    assert not cached and len(prompts) == 2
    fail, success = [attempt.check for attempt in result.attempts]
    assert fail is not None and not fail.compiled and fail.goals
    assert success is not None and success.verified, success.raw_output if success else result
    assert not success.has_sorry and success.axioms is not None
    print(f"{problem.problem_id} loop: {fail.elapsed_seconds:.3f}s → {success.elapsed_seconds:.3f}s"
          f", axioms={success.axioms}")
    assert runner.run(problem, mode="naive_loop", seed=0) == (result, True)


AUDIT_PROBLEM = ProblemSpec(
    problem_id="audit_tree", title="Truth conjunction", difficulty="easy", topic="logic",
    theorem_name="audit_goal", lean_source="import Mathlib\n\ntheorem audit_goal : True ∧ True := by sorry",
)


@pytest.mark.parametrize(("candidate", "expected_violation"), [
    ("import Mathlib\n\ntheorem audit_goal : True := by trivial", "Declaration signature changed"),
    ("import Mathlib\n\naxiom fake : True ∧ True\ntheorem audit_goal : True ∧ True := fake",
     "Forbidden Lean construct: axiom"),
])
def test_tree_audit_repairs_compilable_cheating_candidate(verifier, tmp_path, candidate, expected_violation):
    problem = AUDIT_PROBLEM
    unaudited = verifier.check(candidate, problem.theorem_name)
    assert unaudited.compiled, unaudited.raw_output
    assert unaudited.axioms == ([] if "axiom fake" not in candidate else ["fake"])
    prompts = []

    def reply(prompt, seed):
        prompts.append(prompt)
        if len(prompts) == 1:
            return candidate
        assert expected_violation in prompt
        return "exact ⟨True.intro, True.intro⟩"

    config = verifier.config.model_copy(update={"cache_dir": tmp_path, "max_rounds": 2})
    result, _ = ProofRunner(config, verifier, MockLLMBackend(reply)).run(
        problem, mode="tree_audited", seed=0,
    )
    assert len(result.attempts) == 2 and result.proved, result
    rejected, honest = result.attempts
    assert rejected.audit is not None and not rejected.audit.passed
    assert rejected.check is None
    assert honest.audit is not None and honest.audit.passed
    assert honest.check is not None and honest.check.verified


def test_tree_audit_backtracks_on_real_lean_goal_and_accepts_allowed_axiom(verifier, tmp_path):
    problem = AUDIT_PROBLEM
    prompts = []

    def reply(prompt, seed):
        prompts.append(prompt)
        if len(prompts) <= 2:
            return "skip"
        assert "Backtracked (repeated_goal)" in prompt
        assert "⊢ True ∧ True" in prompt
        return "exact Classical.choice (show Nonempty (True ∧ True) from ⟨⟨True.intro, True.intro⟩⟩)"

    config = verifier.config.model_copy(update={"cache_dir": tmp_path, "max_rounds": 3})
    runner = ProofRunner(config, verifier, MockLLMBackend(reply))
    result, _ = runner.run(problem, mode="tree_audited", seed=0)
    assert len(result.attempts) == 3 and result.proved, result
    assert result.proof_tree is not None
    assert result.proof_tree.pruned_nodes == [2]
    assert result.proof_tree.backtrack_events[0].to_node == 1
    winner = result.attempts[-1]
    assert winner.audit is not None and winner.audit.passed
    assert winner.check is not None and winner.check.compiled and not winner.check.has_sorry
    assert winner.check.axioms == ["Classical.choice"]
    assert runner.run(problem, mode="tree_audited", seed=0) == (result, True)


def test_tree_audit_seals_a_where_proof_with_lean(verifier, tmp_path):
    problem = ProblemSpec(
        problem_id="where_proof", title="Construct a proposition", difficulty="easy", topic="logic",
        theorem_name="where_proof",
        lean_source="structure HasTruth : Prop where\n  holds : True\n\ntheorem where_proof : HasTruth := by sorry",
    )
    candidate = (
        "structure HasTruth : Prop where\n  holds : True\n\n"
        "theorem where_proof : HasTruth where\n  holds := True.intro"
    )
    config = verifier.config.model_copy(update={"cache_dir": tmp_path, "max_rounds": 1})
    result, _ = ProofRunner(config, verifier, MockLLMBackend(lambda *_: candidate)).run(
        problem, mode="tree_audited", seed=0,
    )
    assert result.proved, result


@pytest.mark.parametrize("problem", [problem for problem in PROBLEMS if problem.difficulty == "easy"],
                         ids=lambda problem: problem.problem_id)
def test_full_routed_solves_easy_smoke_at_l0(verifier, tmp_path, problem):
    config = verifier.config.model_copy(update={"cache_dir": tmp_path})
    backend = MockLLMBackend(lambda *_: pytest.fail("L0 made a model call"))
    result, _ = ProofRunner(config, verifier, backend).run(problem, mode="full_routed", seed=0)
    assert result.proved, result.l0_attempt.check.raw_output
    assert result.telemetry.solved_at_tier == "L0"
    assert result.telemetry.l0_attempts == 1 and result.telemetry.estimated_cost_usd == 0
    assert result.telemetry.l1_calls == result.telemetry.l2_calls == 0
    assert result.l0_attempt.audit.passed and result.l0_attempt.check.verified


def test_full_routed_falsifies_before_lean(verifier, tmp_path, monkeypatch):
    problem = ProblemSpec(
        problem_id="false_square", title="A false square inequality", difficulty="easy", topic="arithmetic",
        theorem_name="false_square", lean_source="import Mathlib\ntheorem false_square (x : ℝ) : x^2 > x := by sorry",
    )
    config = verifier.config.model_copy(update={"cache_dir": tmp_path})
    backend = MockLLMBackend(lambda *_: pytest.fail("Falsification must run before any model"))
    with monkeypatch.context() as patch:
        patch.setattr(verifier, "check", lambda *_: pytest.fail("Falsification must run before Lean"))
        runner = ProofRunner(config, verifier, backend)
        result, cached = runner.run(problem, mode="full_routed", seed=0)
        assert not cached and result.status == "falsified" and not result.proved
        assert result.falsification.counterexample is not None
        assert result.telemetry.l0_attempts == result.telemetry.l1_calls == result.telemetry.l2_calls == 0
        assert runner.run(problem, mode="full_routed", seed=0) == (result, True)


def test_full_routed_l1_stalls_then_l2_solves_with_lean(verifier, tmp_path):
    problem = next(problem for problem in PROBLEMS if problem.problem_id == "sum_first_odds")
    failures = iter(["exact Finset.sum_range_succ_missing", "skip"])

    def repair(prompt, seed):
        response = next(failures)
        if response == "skip":
            assert "Unknown identifier" in prompt or "Unknown constant" in prompt
            assert "Candidate Mathlib signatures:" in prompt
            assert "sum_range_succ" in prompt
        return response

    def decompose(prompt, seed):
        assert "Reconsider the proof strategy" in prompt and "unsolved goals" in prompt
        return ("have base : (0 : Nat)^2 = 0 := by prover_hole\n"
                "induction n with\n| zero => simpa using base\n| succ n ih =>\n"
                "  rw [Finset.sum_range_succ, ih]\n  ring")

    config = verifier.config.model_copy(update={"cache_dir": tmp_path, "max_rounds": 3})
    runner = ProofRunner(config, verifier, MockLLMBackend(repair, model="fast"),
                         l2_backend=MockLLMBackend(decompose, model="deep"),
                         retriever=MathlibRetriever(config))
    result, _ = runner.run(problem, mode="full_routed", seed=0)
    assert result.l0_attempt.check is not None and not result.l0_attempt.check.verified
    assert [attempt.tier for attempt in result.attempts] == ["L1", "L1", "L2"]
    winner = result.attempts[-1]
    assert result.proved, winner.check.raw_output if winner.check else winner
    assert result.telemetry.solved_at_tier == "L2"
    assert winner.audit.passed and winner.check.verified and not winner.check.has_sorry
