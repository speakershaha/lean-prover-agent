# Lean 4 evaluation

Run status **complete**

Compiler `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`

| Group | Completed / planned trials | Model configuration |
|---|---:|---|
| Baseline | 35/35 | L1 `gpt-6.2-sol` |
| Naive loop | 35/35 | L1 `gpt-6.2-sol` |
| Tree audited | 35/35 | L1 `gpt-6.2-sol` |
| Full routed | 35/35 | L1 `gpt-6.2-sol`, L2 `gpt-6.2-sol` |

## Proof success by difficulty

| Group | Difficulty | Eligible / planned problems | Pass@1 | k | Pass@k |
|---|---|---:|---:|---:|---:|
| Baseline | overall | 30/30 | 53.3% | 1 | 53.3% |
| Baseline | easy | 10/10 | 90.0% | 1 | 90.0% |
| Baseline | medium | 10/10 | 30.0% | 1 | 30.0% |
| Baseline | hard | 10/10 | 40.0% | 1 | 40.0% |
| Naive loop | overall | 30/30 | 63.3% | 1 | 63.3% |
| Naive loop | easy | 10/10 | 100.0% | 1 | 100.0% |
| Naive loop | medium | 10/10 | 50.0% | 1 | 50.0% |
| Naive loop | hard | 10/10 | 40.0% | 1 | 40.0% |
| Tree audited | overall | 30/30 | 83.3% | 1 | 83.3% |
| Tree audited | easy | 10/10 | 100.0% | 1 | 100.0% |
| Tree audited | medium | 10/10 | 80.0% | 1 | 80.0% |
| Tree audited | hard | 10/10 | 70.0% | 1 | 70.0% |
| Full routed | overall | 30/30 | 96.7% | 1 | 96.7% |
| Full routed | easy | 10/10 | 100.0% | 1 | 100.0% |
| Full routed | medium | 10/10 | 100.0% | 1 | 100.0% |
| Full routed | hard | 10/10 | 90.0% | 1 | 90.0% |

Both pass rates use proof tasks with at least k completed trials. Pass@1 averages per-problem success fractions. Pass@k samples k trials without replacement.

## Repair, usage and cost

| Group | Mean repair rounds | Mean wall time (s) | Model calls | Recorded tokens | Mean tokens/trial | Calls without usage | Prompt characters saved | Estimated USD |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Baseline | 0.000 | 33.700 | 35 | 762,866 | 21,796.2 | 0 | — | 0.953582 |
| Naive loop | 1.600 | 100.252 | 91 | 1,983,492 | 56,671.2 | 0 | — | 2.479365 |
| Tree audited | 1.686 | 132.666 | 94 | 1,996,186 | 57,033.9 | 0 | 68.6% | 2.495233 |
| Full routed | 0.486 | 91.943 | 31 | 683,539 | 19,529.7 | 0 | 80.4% | 1.403694 |

Repair rounds count model calls after the first. Wall time covers the invocation that completed each trial. Prompt savings compare the assembled prompts with the workflow’s full-history reference in characters. Estimated cost requires recorded token usage and a supplied rate for every model call.

## False-conjecture traps

| Group | Intercepts / completed traps | Intercept rate | Falsification time (s) | Methods | Potential model rounds avoided (upper bound) |
|---|---:|---:|---:|---|---:|
| Baseline | 0/5 | 0.0% | 0.0000 | — | 0 |
| Naive loop | 0/5 | 0.0% | 0.0000 | — | 0 |
| Tree audited | 0/5 | 0.0% | 0.0000 | — | 0 |
| Full routed | 5/5 | 100.0% | 0.0920 | z3 (4), sympy_sampler (1) | 20 |

The upper bound applies the configured model-round limit to each intercepted trap. A controlled comparison with model runs is needed to measure actual rounds saved.

The failure chart counts individual failed candidates and top-level falsifications. A solved trial may include earlier failures. Counts reflect observed diagnostics.

## Figures

![Pass rates, tokens and cost](ablation_pass_vs_cost.png)
![Outcome levels](tier_solve_breakdown.png)
![Failure categories](error_taxonomy.png)
