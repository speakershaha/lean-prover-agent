from pathlib import Path

import pytest

from lean_prover_agent.config import AgentConfig
from lean_prover_agent.dataset import load_benchmark
from lean_prover_agent.llm_backend import LLMBackendError, MockLLMBackend
from lean_prover_agent.models import LeanCheckResult, LeanDiagnostic, ProblemSpec
from lean_prover_agent.runner import ProofRunner

BENCH = Path(__file__).resolve().parents[1] / "benchmarks" / "smoke_5.json"


def test_benchmark_shape():
    problems = load_benchmark(BENCH)
    assert [problem.difficulty for problem in problems] == ["easy", "easy", "medium", "medium", "hard"]


def test_feedback_and_cached_resume(tmp_path):
    class FakeLean:
        def check(self, source, name):
            assert source.startswith("theorem p : True := by\n")
            assert name == "p"
            if "  trivial" in source:
                return LeanCheckResult(returncode=0, elapsed_seconds=0, axioms=[])
            assert source.endswith("  skip\n")
            return LeanCheckResult(
                returncode=1, elapsed_seconds=0, goals=["⊢ True"],
                diagnostics=[LeanDiagnostic(
                    severity="error", line=2, column=2, message="unsolved goals\n⊢ True",
                )],
            )

    prompts = []

    def reply(prompt, seed):
        assert seed == 8
        prompts.append(prompt)
        if len(prompts) == 1:
            return "skip"
        assert "error at 2:2: unsolved goals" in prompt
        assert "Unsolved goals:\n⊢ True" in prompt
        return "\x60\x60\x60lean\ntrivial\n\x60\x60\x60"

    problem = ProblemSpec(problem_id="p", title="True", difficulty="easy", topic="logic",
                          theorem_name="p", lean_source="theorem p : True := by sorry")
    config = AgentConfig(cache_dir=tmp_path, max_rounds=2)
    runner = ProofRunner(config, FakeLean(), MockLLMBackend(reply))
    result, cached = runner.run(problem, mode="naive_loop", seed=8)
    assert result.proved and not cached
    assert len(result.attempts) == 2

    def interrupted(*args):
        raise LLMBackendError("unexpected model call")

    resumed = ProofRunner(config, FakeLean(), MockLLMBackend(interrupted))
    assert resumed.run(problem, mode="naive_loop", seed=8) == (result, True)
    for mode, seed in (("baseline", 8), ("naive_loop", 9)):
        with pytest.raises(LLMBackendError):
            resumed.run(problem, mode=mode, seed=seed)
    assert len(list(tmp_path.glob("*.json"))) == 1


def test_baseline_stops_after_one_round(tmp_path):
    class FakeLean:
        def check(self, source, name):
            return LeanCheckResult(returncode=1, elapsed_seconds=0)

    problem = load_benchmark(BENCH)[0]
    config = AgentConfig(cache_dir=tmp_path, max_rounds=3)
    runner = ProofRunner(config, FakeLean(), MockLLMBackend(lambda prompt, seed: "skip"))
    result, cached = runner.run(problem, mode="baseline", seed=0)
    assert not cached and not result.proved and len(result.attempts) == 1
    assert runner.run(problem, mode="baseline", seed=0) == (result, True)


def test_resumes_after_interrupted_feedback_round(tmp_path):
    class FakeLean:
        def check(self, source, name):
            if "  trivial" in source:
                return LeanCheckResult(returncode=0, elapsed_seconds=0, axioms=[])
            return LeanCheckResult(returncode=1, elapsed_seconds=0, raw_output="unsolved goals")

    problem = load_benchmark(BENCH)[0]
    config = AgentConfig(cache_dir=tmp_path, max_rounds=4)
    verifier = FakeLean()

    def interrupted(prompt, seed):
        if "Previous tactic body:" in prompt:
            raise LLMBackendError("interrupted")
        return "skip"

    def resume(prompt, seed):
        assert "Previous tactic body:\nskip" in prompt
        assert "Lean diagnostics:\nunsolved goals" in prompt
        return "trivial"

    with pytest.raises(LLMBackendError, match="interrupted"):
        ProofRunner(config, verifier, MockLLMBackend(interrupted)).run(problem, mode="naive_loop", seed=0)

    runner = ProofRunner(config, verifier, MockLLMBackend(resume))
    result, cached = runner.run(problem, mode="naive_loop", seed=0)
    assert result.proved and not cached
    assert [attempt.round_number for attempt in result.attempts] == [1, 2]
    assert runner.run(problem, mode="naive_loop", seed=0) == (result, True)
