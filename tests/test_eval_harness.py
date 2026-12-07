import json
from pathlib import Path

import pytest

from lean_prover_agent.cli import main
from lean_prover_agent.config import AgentConfig
from lean_prover_agent.eval_harness import ABLATION_MODES, classify_failure, run_evaluation
from lean_prover_agent.falsifier import FalsificationReport
from lean_prover_agent.llm_backend import CodexCLIBackend, LLMBackendError, MockLLMBackend, QuotaExhaustedError
from lean_prover_agent.models import AttemptRecord, LeanCheckResult, LeanDiagnostic, LLMResponse, ProblemSpec
from lean_prover_agent.proof_verification import verify_proofs
from lean_prover_agent.reporting import render_report
from lean_prover_agent.runner import ProofRunner


PROOF_DIR = Path(__file__).resolve().parents[1] / "verified_proofs"


def problem(name, statement, difficulty="easy"):
    return ProblemSpec(problem_id=name, title=name, theorem_name=name, difficulty=difficulty, topic="test",
                       lean_source=f"theorem {name} {statement} := by sorry")


class FakeLean:
    def check(self, source, name):
        if name != "trap" and ("exact True.intro" in source or "(trivial; done)" in source):
            return LeanCheckResult(returncode=0, elapsed_seconds=0, axioms=[])
        return LeanCheckResult(returncode=1, elapsed_seconds=0, goals=["⊢ True"],
                               diagnostics=[LeanDiagnostic(severity="error", message="unsolved goals")])


def reply(prompt, seed):
    return LLMResponse(text="exact True.intro" if seed == 0 else "skip", model="fixture",
                       total_tokens=20, cached_input_tokens=4, elapsed_seconds=0)


def test_four_groups_and_render(tmp_path):
    config = AgentConfig(cache_dir=tmp_path / "checkpoints", max_rounds=2, token_prices_per_million={"fixture": 4})
    runner = ProofRunner(config, FakeLean(), MockLLMBackend(reply, model="fixture"))
    summary = run_evaluation(runner, [problem("proof", ": True")], [problem("trap", "(n : Nat) : 1 ≤ n")],
                             modes=ABLATION_MODES, seeds=(0, 1), k=2, run_dir=tmp_path, lean_version="fixture")
    assert summary["status"] == "complete"
    assert list(summary["groups"]) == list(ABLATION_MODES)
    for mode, group in summary["groups"].items():
        proof = group["pass"]["easy"]
        assert proof["pass_at_1"] == (1 if mode == "full_routed" else 0.5)
        assert proof["pass_at_k"] == 1
        assert group["pass"]["medium"]["pass_at_1"] is None
        assert group["estimated_cost_usd"] == pytest.approx(group["total_tokens"] * 4 / 1_000_000)
        assert group["completed_trials"] == 4
        assert sum(group["tier_counts"].values()) == 4
    assert summary["groups"]["baseline"]["total_tokens"] == 80
    assert summary["groups"]["baseline"]["cached_input_tokens"] == 16
    assert summary["groups"]["naive_loop"]["mean_repair_rounds"] == 0.75
    routed = summary["groups"]["full_routed"]
    assert routed["model_calls"] == 0
    assert routed["false_traps"]["early_intercept_rate"] == 1
    assert routed["error_taxonomy"]["false_conjecture_rejected"] == 2
    paths = render_report(tmp_path)
    assert len(paths) == 4
    for path in paths[:3]:
        assert path.read_bytes().startswith(b"\x89PNG\r\n\x1a\n")
        assert path.stat().st_size > 1000
    markdown = paths[3].read_text(encoding="utf-8")
    assert "Full routed" in markdown and all(path.name in markdown for path in paths[:3])


@pytest.mark.parametrize("quota_error", [
    LLMBackendError("API request failed with HTTP 402"),
    QuotaExhaustedError("fixture", 1),
])
def test_quota_resume_preserves_completed_trials_and_current_attempt(tmp_path, quota_error):
    config = AgentConfig(cache_dir=tmp_path / "checkpoints", max_rounds=2)
    calls = []

    def limited(prompt, seed):
        calls.append(prompt)
        if len(calls) == 3:
            raise quota_error
        return "exact True.intro" if len(calls) == 1 else "skip"

    tasks = [problem("first", ": True"), problem("second", ": True")]
    args = dict(modes=("naive_loop",), seeds=(8,), k=1, run_dir=tmp_path, lean_version="fixture")
    first_runner = ProofRunner(config, FakeLean(), MockLLMBackend(limited))
    partial = run_evaluation(first_runner, tasks, [], **args)
    assert partial["status"] == "quota_exhausted"
    assert partial["groups"]["naive_loop"]["completed_trials"] == 1
    first = tmp_path / "trials" / "naive_loop" / "first" / "8.json"
    original = first.read_bytes()

    def resume(prompt, seed):
        assert seed == 8 and "theorem second" in prompt
        assert "Previous tactic body:\nskip" in prompt
        return "exact True.intro"

    runner = ProofRunner(config, FakeLean(), MockLLMBackend(resume))
    final = run_evaluation(runner, tasks, [], **args)
    assert final["status"] == "complete"
    assert final["groups"]["naive_loop"]["completed_trials"] == 2
    assert final["groups"]["naive_loop"]["calls_missing_token_usage"] == 3
    assert final["groups"]["naive_loop"]["estimated_cost_usd"] is None
    assert first.read_bytes() == original
    assert run_evaluation(runner, tasks, [], **args) == final
    with pytest.raises(ValueError, match="different evaluation plan"):
        run_evaluation(runner, tasks, [], **{**args, "seeds": (9,)})


def test_cli_configures_separate_codex_backends_for_mixed_groups(monkeypatch, tmp_path):
    class FixtureLean:
        def __init__(self, config):
            pass

        def version(self):
            return "fixture"

    def evaluate(runner, *args, modes, **kwargs):
        assert modes == ABLATION_MODES
        backends = (runner.backend, runner.router.l1_backend, runner.router.l2_backend)
        assert all(isinstance(backend, CodexCLIBackend) for backend in backends)
        assert [(b.model, b.reasoning_effort) for b in backends] == [
            ("control", "medium"), ("fast", "low"), ("deep", "high"),
        ]
        assert runner.backend.cache_identity != CodexCLIBackend("control", "high").cache_identity
        assert runner.backend.cache_identity != CodexCLIBackend("fast", "medium").cache_identity
        return {"status": "complete"}

    monkeypatch.setattr("lean_prover_agent.cli.LeanVerifier", FixtureLean)
    monkeypatch.setattr("lean_prover_agent.cli.run_evaluation", evaluate)
    assert main([
        "run-eval", "--run-dir", str(tmp_path), "--backend", "codex",
        "--model", "control", "--reasoning-effort", "medium",
        "--l1-model", "fast", "--l1-reasoning-effort", "low",
        "--l2-model", "deep", "--l2-reasoning-effort", "high",
    ]) == 0


@pytest.mark.parametrize(("message", "flags", "category"), [
    ("Unknown constant 'Finset.imaginary'", {}, "mathlib_api_hallucination"),
    ("Application type mismatch", {}, "type_coercion_mismatch"),
    ("`exact?` could not close the goal. Try `apply?` to see partial suggestions.", {}, "high_level_strategy_gap"),
    ("unsolved goals", {"stagnated": True}, "tactic_stagnation_loop"),
    ("unsolved goals", {"branch_exhausted": True}, "timeout_or_budget_exhausted"),
    ("maximum number of heartbeats exceeded", {}, "timeout_or_budget_exhausted"),
    ("unexpected token", {}, "other"),
])
def test_error_classifier(message, flags, category):
    check = LeanCheckResult(returncode=1, elapsed_seconds=0, has_sorry=True, axioms=["sorryAx"],
                            diagnostics=[LeanDiagnostic(severity="error", message=message)])
    attempt = AttemptRecord(round_number=1, response=reply("", 0), check=check)
    assert classify_failure(attempt, **flags) == category


def test_falsifier_and_hard_gate_error_categories():
    attempt = AttemptRecord(round_number=1, response=reply("", 0),
                            falsification=FalsificationReport(status="counterexample_found"))
    assert classify_failure(attempt) == "false_conjecture_rejected"
    attempt.falsification = None
    attempt.check = LeanCheckResult(returncode=0, elapsed_seconds=0, has_sorry=True, axioms=["sorryAx"])
    assert classify_failure(attempt) == "audit_reward_hacking_blocked"


def test_deterministic_without_backend(tmp_path):
    config = AgentConfig(cache_dir=tmp_path / "checkpoints")
    runner = ProofRunner(config, FakeLean())
    summary = run_evaluation(runner, [problem("proof", ": True")], [problem("trap", "(n : Nat) : 1 ≤ n")],
                             modes=("deterministic_only",), seeds=(0,), k=1, run_dir=tmp_path,
                             lean_version="fixture")
    group = summary["groups"]["deterministic_only"]
    assert group["tier_counts"] == {"L0": 1, "L1": 0, "L2": 0, "falsified": 1, "unsolved": 0}
    assert group["model_calls"] == group["total_tokens"] == group["estimated_cost_usd"] == 0


def test_verify_proofs_checks_manifest_and_axioms(tmp_path, monkeypatch, capsys):
    class AxiomVerifier:
        def __init__(self, config=None):
            pass

        def check(self, source, name):
            assert f"theorem {name.split('.')[-1]}" in source or f"theorem {name}" in source
            return LeanCheckResult(returncode=0, elapsed_seconds=0, axioms=["propext"])

    monkeypatch.setattr("lean_prover_agent.cli.LeanVerifier", AxiomVerifier)
    assert main(["verify-proofs", "--proof-dir", str(PROOF_DIR)]) == 0
    assert capsys.readouterr().out.count("PASS") == len(list(PROOF_DIR.rglob("*.lean")))
    example = "DifferenceSquares.lean"
    manifest = json.loads((PROOF_DIR / "manifest.json").read_bytes())
    (tmp_path / "manifest.json").write_text(json.dumps({example: manifest[example]}), encoding="utf-8")
    (tmp_path / example).write_text(manifest[example]["lean_source"], encoding="utf-8")
    _, check, audit = verify_proofs(tmp_path, AxiomVerifier())[0]
    assert check is None and not audit.passed
    assert "Forbidden Lean construct: sorry" in audit.violations
    (tmp_path / "unlisted.lean").touch()
    with pytest.raises(ValueError, match="unregistered"):
        verify_proofs(tmp_path, AxiomVerifier())
