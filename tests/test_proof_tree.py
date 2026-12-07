import pytest

from lean_prover_agent.config import AgentConfig
from lean_prover_agent.llm_backend import LLMBackendError, MockLLMBackend
from lean_prover_agent.models import LeanCheckResult, LeanDiagnostic, ProblemSpec
from lean_prover_agent.proof_tree import ProofNode, StagnationDetector, goal_signature
from lean_prover_agent.runner import ProofRunner


PROBLEM = ProblemSpec(
    problem_id="tree", title="Truth", difficulty="easy", topic="logic",
    theorem_name="tree_goal", lean_source="theorem tree_goal : True := by sorry",
)


def failed(message, goals=()):
    return LeanCheckResult(
        returncode=1, elapsed_seconds=0, goals=list(goals),
        diagnostics=[LeanDiagnostic(severity="error", message=message)],
    )


class FakeLean:
    def check(self, source, name):
        assert name == PROBLEM.theorem_name
        if "trivial" in source:
            return LeanCheckResult(returncode=0, elapsed_seconds=0, axioms=[])
        if "skip" in source:
            return failed("unsolved goals\n⊢ True", ("⊢ True",))
        return failed("unknown identifier\n" + "Verbose secondary detail " * 500)


def test_goal_signature_renames_locals_and_removes_position_and_case_noise():
    first = ["Candidate.lean:8:3: case left\nn✝ : Nat\nh : n✝ = ?m.17\n⊢ n✝ = ?m.17"]
    renamed = ["Candidate.lean:20:9: case right\nm✝ : Nat\nw : m✝ = ?m.70\n⊢  m✝ = ?m.70"]
    assert goal_signature(first) == goal_signature(renamed)
    assert goal_signature(first) != goal_signature(["n : Nat\nh : n = ?m.17\n⊢ n = ?m.18"])
    assert goal_signature(first) != goal_signature(first + ["⊢ False"])
    assert goal_signature([]) is None


def test_repeated_goal_prunes_and_checkpoint_resumes_at_ancestor(tmp_path):
    config = AgentConfig(cache_dir=tmp_path, max_rounds=3)
    prompts = []

    def interrupted(prompt, seed):
        prompts.append(prompt)
        if len(prompts) == 3:
            assert "Backtracked (repeated_goal)" in prompt
            raise LLMBackendError("interrupted")
        return "skip"

    with pytest.raises(LLMBackendError, match="interrupted"):
        ProofRunner(config, FakeLean(), MockLLMBackend(interrupted)).run(
            PROBLEM, mode="tree_audited", seed=11,
        )

    def resume(prompt, seed):
        assert seed == 11 and prompt == prompts[-1]
        return "trivial"

    runner = ProofRunner(config, FakeLean(), MockLLMBackend(resume))
    result, cached = runner.run(PROBLEM, mode="tree_audited", seed=11)
    assert result.proved and not cached
    tree = result.proof_tree
    assert tree is not None
    assert [(node.parent_id, node.status) for node in tree.nodes] == [
        (None, "expanded"), (0, "expanded"), (1, "pruned"), (1, "solved"),
    ]
    assert tree.nodes[1].goal_signature == tree.nodes[2].goal_signature
    assert tree.pruned_nodes == [2]
    assert tree.backtrack_events[0].to_node == 1
    assert runner.run(PROBLEM, mode="tree_audited", seed=11) == (result, True)


def test_consecutive_errors_prune_and_prompt_excludes_verbose_history(tmp_path):
    config = AgentConfig(cache_dir=tmp_path, max_rounds=3, stagnation_threshold=2)
    prompts = []

    def reply(prompt, seed):
        prompts.append(prompt)
        return ["missing_one", "missing_two", "trivial"][len(prompts) - 1]

    result, _ = ProofRunner(config, FakeLean(), MockLLMBackend(reply)).run(
        PROBLEM, mode="tree_audited", seed=0,
    )
    assert result.proved
    tree = result.proof_tree
    assert tree is not None and tree.pruned_nodes == [2]
    assert tree.backtrack_events[0].reason == "stagnant_error"
    assert "Backtracked (stagnant_error)" in prompts[2]
    assert "missing_two" in prompts[2]
    assert all("Verbose secondary detail" not in prompt for prompt in prompts)
    metrics = result.attempts[-1].prompt_metrics
    assert metrics is not None and metrics.prompt_chars == len(prompts[2])
    assert metrics.prompt_chars_saved > 20_000 and metrics.estimated_prompt_tokens_saved > 0


def test_progress_resets_error_stagnation():
    detector = StagnationDetector(error_threshold=2)
    parent = ProofNode(node_id=1, parent_id=0, depth=1, goal_count=2, error_category="tactic_failed")
    child = ProofNode(node_id=2, parent_id=1, depth=2, goal_count=1, error_category="tactic_failed")
    assert detector.detect(child, [parent]) is None
    child.goal_count = 2
    assert detector.detect(child, [parent]) == "stagnant_error"


def test_branch_budget_can_exhaust_root_and_stop_model_calls(tmp_path):
    config = AgentConfig(cache_dir=tmp_path, max_rounds=5, branch_budget=1)
    runner = ProofRunner(config, FakeLean(), MockLLMBackend(lambda *_: "missing"))
    result, cached = runner.run(PROBLEM, mode="tree_audited", seed=0)
    assert not result.proved and not cached and len(result.attempts) == 1
    tree = result.proof_tree
    assert tree is not None and tree.active_node is None
    assert tree.backtrack_events[0].reason == "branch_budget"
    assert tree.pruned_nodes == [1, 0]
    assert runner.run(PROBLEM, mode="tree_audited", seed=0) == (result, True)
