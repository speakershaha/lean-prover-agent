import json

import pytest

from lean_prover_agent import cli
from lean_prover_agent.config import AgentConfig
from lean_prover_agent.llm_backend import MockLLMBackend
from lean_prover_agent.models import LeanCheckResult, LeanDiagnostic, LLMResponse, ProblemSpec
from lean_prover_agent.router import MathlibRetriever
from lean_prover_agent.runner import ProofRunner


PROBLEM = ProblemSpec(
    problem_id="routed", title="A target", difficulty="easy", topic="arithmetic",
    theorem_name="target", lean_source="import Mathlib\ntheorem target (n : Nat) : n = n := by sorry",
)


def verified():
    return LeanCheckResult(returncode=0, elapsed_seconds=0, axioms=[])


def failed(message, *goals):
    return LeanCheckResult(returncode=1, elapsed_seconds=0, goals=list(goals),
                           diagnostics=[LeanDiagnostic(severity="error", message=message)])


class StubVerifier:
    def __init__(self, *results):
        self.sources = []
        self.results = iter(results)

    def check(self, source, theorem):
        self.sources.append(source)
        return next(self.results)


def test_l0_is_audited_free_and_cached(tmp_path):
    verifier = StubVerifier(verified())
    backend = MockLLMBackend(lambda *_: pytest.fail("L0 called an LLM"))
    runner = ProofRunner(AgentConfig(cache_dir=tmp_path), verifier, backend)
    result, cached = runner.run(PROBLEM, mode="full_routed", seed=0)
    assert result.proved and not cached
    assert result.l0_attempt.audit.passed
    assert "omega" in verifier.sources[0] and "; done" in verifier.sources[0]
    assert result.telemetry.l0_attempts == len(verifier.sources) == 1
    assert result.telemetry.solved_at_tier == "L0"
    assert result.telemetry.l1_calls == result.telemetry.l2_calls == result.telemetry.estimated_cost_usd == 0
    assert runner.run(PROBLEM, mode="full_routed", seed=0) == (result, True)


def test_l1_repairs_syntax_and_injects_mathlib_signatures(tmp_path):
    verifier = StubVerifier(failed("tactic failed"), failed("unexpected token ']'"),
                           failed("Unknown identifier `Nat.add_comm_missing`"), verified())
    replies = iter(["exact", "exact Nat.add_comm_missing", "rfl"])
    prompts = []

    def repair(prompt, seed):
        prompts.append(prompt)
        return next(replies)

    config = AgentConfig(cache_dir=tmp_path, max_rounds=3, escalate_after_rounds=3)
    index = MathlibRetriever(signatures={"Nat.add_comm": "theorem Nat.add_comm (n m : Nat) : n + m = m + n"})
    runner = ProofRunner(config, verifier, MockLLMBackend(repair),
                         l2_backend=MockLLMBackend(lambda *_: pytest.fail("Unexpected L2")), retriever=index)
    result, _ = runner.run(PROBLEM, mode="full_routed", seed=0)
    assert result.proved and result.telemetry.solved_at_tier == "L1"
    assert "unexpected token" in prompts[1]
    assert "theorem Nat.add_comm (n m : Nat)" in prompts[2]
    assert result.telemetry.l1_calls == 3


def test_l1_stagnation_cost_and_resume(tmp_path):
    verifier = StubVerifier(failed("initial failure", "⊢ A", "⊢ B"),
                           failed("tactic failed", "⊢ C", "⊢ D"),
                           failed("unsolved goals", "⊢ E", "⊢ F"), verified())
    config = AgentConfig(cache_dir=tmp_path, max_rounds=2, token_prices_per_million={"L1": 2, "deep": 10})
    cheap = MockLLMBackend(lambda *_: LLMResponse(text="skip", model="cheap", elapsed_seconds=0,
                                                prompt_tokens=10, completion_tokens=5), model="cheap")
    deep = MockLLMBackend(lambda *_: LLMResponse(text="rfl", model="deep", elapsed_seconds=0,
                                                total_tokens=60), model="deep")
    runner = ProofRunner(config, verifier, cheap, l2_backend=deep)
    initial, _ = runner.run(PROBLEM, mode="full_routed", seed=0)
    assert not initial.proved and initial.telemetry.l1_calls == 2
    continued = ProofRunner(config.model_copy(update={"max_rounds": 3}), verifier, cheap, l2_backend=deep)
    result, cached = continued.run(PROBLEM, mode="full_routed", seed=0)
    assert not cached and result.proved
    assert [attempt.tier for attempt in result.attempts] == ["L1", "L1", "L2"]
    telemetry = result.telemetry
    assert telemetry.l0_attempts == 1 and telemetry.l1_calls == 2 and telemetry.l2_calls == 1
    assert telemetry.l1_tokens == 30 and telemetry.l2_tokens == 60
    assert telemetry.l1_usage_missing == telemetry.l2_usage_missing == 0
    assert telemetry.estimated_cost_usd == pytest.approx(0.00066)
    assert telemetry.solved_at_tier == "L2"
    assert continued.run(PROBLEM, mode="full_routed", seed=0) == (result, True)


def test_bad_have_branches_without_compiling_and_l0_fills_new_lemma(tmp_path):
    verifier = StubVerifier(failed("initial failure"), verified())

    def replan(prompt, seed):
        assert "have doomed : n + 1 = n" in prompt
        assert "Exact counterexample: {'n':" in prompt
        return "have fixed : n = n := by prover_hole\nexact fixed"

    config = AgentConfig(cache_dir=tmp_path, max_rounds=2)
    cheap = MockLLMBackend(lambda *_: "have doomed : n + 1 = n := by rfl\nrfl")
    runner = ProofRunner(config, verifier, cheap, l2_backend=MockLLMBackend(replan, model="deep"))
    result, _ = runner.run(PROBLEM, mode="full_routed", seed=0)
    assert result.proved and result.telemetry.solved_at_tier == "L2"
    assert result.attempts[0].check is None
    assert len(verifier.sources) == 2 and "prover_hole" not in verifier.sources[-1]
    assert result.telemetry.falsification_triggered
    assert result.proof_tree.backtrack_events[-1].reason == "falsified_lemma"


@pytest.mark.parametrize("mode", ["baseline", "naive_loop", "tree_audited", "full_routed"])
def test_cli_modes_and_json_cache(mode, tmp_path, monkeypatch, capsys):
    verifier = StubVerifier(verified())
    monkeypatch.setattr(cli, "LeanVerifier", lambda _: verifier)
    bench = tmp_path / "smoke.json"
    bench.write_text(json.dumps([PROBLEM.model_dump(exclude_none=True)]), encoding="utf-8")
    args = ["run-mvp", "--mode", mode, "--bench", str(bench), "--cache-dir", str(tmp_path / "cache"),
            "--l1-backend", "mock", "--l2-backend", "mock", "--l2-model", "deep"]
    assert cli.main(args) == 0
    summary = json.loads(capsys.readouterr().out.splitlines()[0])
    assert summary["proved"] and not summary["cached"]
    assert cli.main(args) == 0
    summary = json.loads(capsys.readouterr().out.splitlines()[0])
    assert summary["proved"] and summary["cached"] and len(verifier.sources) == 1
