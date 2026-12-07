# Lean Prover Agent

Lean Prover Agent searches for proofs of fixed Lean 4 declarations and checks candidates with Lean and Mathlib. Stage 3A adds a 30-theorem benchmark, five false-conjecture traps, four comparable model workflows, and a deterministic reference run. A proof counts only after Lean reports successful compilation, no `sorry`, and axioms within `propext`, `Classical.choice`, and `Quot.sound`. The audited workflows also check that the candidate preserves the declaration and trusted preamble.

```mermaid
flowchart LR
    Task["Lean theorem skeleton"] --> Group{"Evaluation group"}
    Group --> Base["Baseline or naive repair loop"]
    Group --> Tree["Audited proof tree"]
    Group --> Falsifier["Full routed or deterministic only"]
    Falsifier --> Counterexample["Z3 / SymPy counterexample search"]
    Counterexample -->|Witness| Reject["Early rejection"]
    Counterexample -->|No witness| L0["L0 tactics"]
    L0 -->|Unsolved in full routed| L1["L1 repair with Mathlib retrieval"]
    L1 -->|Stagnation| L2["L2 strategy and typed subgoals"]
    L2 --> Tree
    L1 --> Tree
    L0 --> Audit["Statement and proof audit"]
    Tree --> Audit
    Audit --> Verify["Lean checker and axiom audit"]
    Base --> Verify
    Verify -->|Failure diagnostics| Feedback["Repair feedback and checkpoints"]
    Verify -->|Proof accepted| Report["Metrics and report"]
    Reject --> Report
```

## Implementation

1. **Proof-tree search and context compression.** The tree tracks goal signatures and failed approaches, backtracks on stagnation or branch exhaustion, and builds prompts from the active branch. Reports record prompt-character savings against the workflow’s full-history reference.
2. **Computational falsification.** Z3 searches supported Lean arithmetic statements for witnesses. SymPy checks exact samples for supported cases outside the SMT encoding, including primality. In full routing, the same gate can reject false intermediate lemmas before compilation. An unsuccessful counterexample search leaves the proof obligation open.
3. **Tiered routing and Mathlib retrieval.** L0 runs a fixed Lean tactic suite. In full routing, L1 consumes real compiler feedback and retrieves local Mathlib signatures. L2 can reconsider the strategy and delegate typed subgoals to the tactic suite.
4. **Proof integrity and axiom audit.** Audited groups lock the trusted declaration, block forbidden constructs, and check dependencies via `#print axioms`. The library also exposes an optional independent back-translation reviewer. The deterministic benchmark uses the static and Lean checks alone.

## Reproduce Stage 3A

Use Python 3.12 and `uv` with a Linux Lean environment. The measured environment used Lean **4.33.1** and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Point `LEAN_PROJECT` at a Lake checkout with this Mathlib cache ready. The workflow provides the matching setup commands. [CI workflow](.github/workflows/ci.yml)

```bash
export LEAN_PROJECT="$HOME/formal-conjectures"
lean=(--lean-mode local --lean-project-dir "$LEAN_PROJECT")
out=runs/stage3a-reproduction

LEAN_TEST_MODE=local LEAN_TEST_PROJECT_DIR="$LEAN_PROJECT" uv run --extra test pytest
uv run lean-prover-agent validate-bench "${lean[@]}" --bench benchmarks/eval_30.json --compile
uv run lean-prover-agent validate-bench "${lean[@]}" --bench benchmarks/false_traps_5.json --compile
uv run lean-prover-agent run-eval "${lean[@]}" --group deterministic_only --run-dir "$out"
uv run lean-prover-agent render-report --run-dir "$out"
uv run lean-prover-agent verify-proofs "${lean[@]}"
```

The proof set has ten problems per difficulty and ten entries adapted from or explicitly benchmarked against `textbook` and `research solved` declarations in the pinned Formal Conjectures checkout. Per-problem source notes describe the transformations. The five traps cover a missing cross term, an overgeneralized prime-generating polynomial, a divisibility error, a signed real inequality, and a zero boundary case. The Stage 4 shortlist preserves the source category, revision and original Lean declarations for five research questions. [Proof set](benchmarks/eval_30.json) · [False traps](benchmarks/false_traps_5.json) · [Open targets](benchmarks/open_targets.json)

## Deterministic reference

The deterministic reference run completed 35 trials with seed 0. Lean accepted all 35 statement skeletons with only the expected `sorry` warnings.

| Difficulty | Proof skeletons accepted | L0 proofs verified |
|---|---:|---:|
| Easy | 10/10 | 10/10 |
| Medium | 10/10 | 3/10 |
| Hard | 10/10 | 3/10 |
| **Total** | **30/30** | **16/30 (53.3%)** |

The difficulty labels reflect intended proof work. Medium and hard had the same success rate in this run. In the hard tier, two proofs closed through direct Mathlib theorem lookup and the irrationality of √2 also closed at L0.

Z3 intercepted **4** traps and the exact SymPy sampler intercepted **1**. All five were intercepted before Lean tactic search or model generation, and the falsifier took **46.1 ms** in total across the traps. The run made **0 model calls**, used **0 model tokens** and incurred **USD 0** in estimated model cost. The configured three-round budget yields a theoretical upper bound of 15 model rounds avoided. The four live groups below use a separate run.

The remote test suite passed **117 tests**, including 18 Lean integration cases. Both example proofs passed `verify-proofs` with zero `sorry` and only standard axioms.

## Live Codex ablation

The local Codex Pro CLI used `gpt-6.2-sol` and checked candidates on remote Lean 4.33.1. Each group completed 30 proof tasks and five false-conjecture traps, once each (140 trials). Each difficulty contains ten theorems. With one seed, pass@k is measured only at k = 1. Calls, tokens, repairs and cost include traps. Equivalent costs apply reference blended rates of $1.25 per million L1 tokens and $5.00 per million L2 tokens. The experiment records token usage, not a subscription invoice.

| Group | Easy / medium / hard solved | Pass@1 | Mean repairs | Calls | Tokens | Equivalent USD |
|---|---:|---:|---:|---:|---:|---:|
| Baseline | 9 / 3 / 4 | 16/30 (53.3%) | 0.000 | 35 | 762,866 | 0.953582 |
| Naive loop | 10 / 5 / 4 | 19/30 (63.3%) | 1.600 | 91 | 1,983,492 | 2.479365 |
| Tree audited | 10 / 8 / 7 | 25/30 (83.3%) | 1.686 | 94 | 1,996,186 | 2.495233 |
| Full routed | 10 / 10 / 9 | 29/30 (96.7%) | 0.486 | 31 | 683,539 | 1.403694 |

![Observed proof success and equivalent cost](docs/results/ablation_pass_vs_cost.png)

Full routing closed 16 proofs at L0, ten at L1 and three at L2. The falsifier intercepted all five traps before generation (four Z3, one SymPy). Changes between groups bundle several interventions. These single-seed totals describe the benchmark and do not isolate individual component effects.

![Outcomes by solver tier](docs/results/tier_solve_breakdown.png)

### Error taxonomy and the remaining hard theorem

The chart counts candidate failures and falsifications. A theorem solved after repair can contribute several events. Full routing recorded 27 strategy-gap labels, three stagnation events, one Mathlib API label, one timeout-or-budget label and five trap rejections. The broad strategy label can accompany an unsolved goal left by a parser error.

![Recorded error categories across workflows](docs/results/error_taxonomy.png)

The sole unresolved proof was `sq_dvd_mersenne`. Given primes p, q and p dividing 2^q − 1, it asks whether divisibility by p² is equivalent for exponents q and p − 1. After L0 failed, both L1 attempts and both L2 attempts failed to compile. The first generated body indented a sibling `have` under `letI`. The second inserted a bare `by` into an existing tactic block. Both L2 candidates again indented a sibling instance declaration, producing an unexpected `:=`. The drafts proposed moving to `ZMod` and reasoning with multiplicative order, but the syntax errors prevented validation of that argument. All four audits report compilation failure. The trial used 47,786 L1 tokens and 55,712 L2 tokens without a verified proof.

A separate diagnostic replay used the archived fourth candidate from `runs/live_eval30_codex/trials/full_routed/sq_dvd_mersenne/0.json`. Removing two surplus leading spaces from its sibling tactics allowed Lean to reach the induction step for (1 + a)ⁿ in `ZMod (p ^ 2)`. There, rewriting failed because abstraction also changed the modulus in the type of a. The recorded proof state already contained `orderOf 2 = q` and `q ∣ p - 1`. This identifies a second, type-dependent rewrite obstruction after syntax repair. The replay used no model call and is excluded from the 140 trials. [Evaluation report](docs/results/EVAL_REPORT.md) · [Aggregate data](docs/results/summary.json)

## Stage 4 formal results

| Result | Statement | Lean theorem | Measured axiom dependencies |
|---|---|---|---|
| A | Infinitely many consecutive prime gaps strictly exceed every earlier gap. | [MaximalPrimeGap.infinite_maximalPrimeGapIndex](verified_proofs/RecordPrimeGaps.lean) | propext, Classical.choice, Quot.sound |
| B | For n > 2 and n mod 24 ≠ 1, there exist 1 ≤ x < y < z with 4/n = 1/x + 1/y + 1/z in ℚ. This covers 23/24 of residue classes (95.83% natural density). | [Erdos242.cover_mod24](verified_proofs/Erdos242Covering.lean) | propext, Classical.choice, Quot.sound |

Upstream revision `e1528c85e79cbeb98f16943eeef9079c068c79e7` supplies the textbook stub in `FormalConjectures/Wikipedia/MaximalPrimeGap.lean` and the open statement in `FormalConjectures/ErdosProblems/242.lean`. A uses the same public import, namespace, definition and theorem signature. B reproduces the ordered existential conclusion and adds the modular hypothesis. A direct remote process measurement (Lake startup, Lean elaboration and axiom printing) took 8.15 s for A and 21.16 s for B. Inserting A’s proof body into a temporary copy of the full upstream file also compiled. Its two other open declarations retained their upstream placeholders. The remaining residue class for B requires separate arguments. [Paper and proof correspondence](paper/erdos242_formalized.tex)

From the repository root on Windows, with the configured SSH host and the pinned checkout (build its import once with `lake build FormalConjecturesUtil`), run

```powershell
.\.venv\Scripts\lean-prover-agent.exe verify-proofs --lean-mode ssh
```
