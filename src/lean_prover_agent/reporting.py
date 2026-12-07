"""Render a completed or interrupted evaluation on a headless machine."""

import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.ticker import MaxNLocator, PercentFormatter

from .eval_harness import ABLATION_MODES, DIFFICULTIES, ERROR_CATEGORIES, TIERS


_MODES = {
    "baseline": "Baseline", "naive_loop": "Naive loop", "tree_audited": "Tree audited",
    "full_routed": "Full routed", "deterministic_only": "Deterministic only",
}
_COLORS = ("#0072B2", "#009E73", "#E69F00", "#CC79A7", "#7F8792")
_TIER_LABELS = dict(zip(TIERS, ("L0", "L1", "L2", "Falsified", "Unsolved"), strict=True))


def _decorate(axis, title: str) -> None:
    axis.set_title(title, loc="left", fontweight="bold")
    axis.set_axisbelow(True)
    axis.grid(axis="y", color="#E1E5EA", linewidth=0.7)
    axis.spines[["top", "right"]].set_visible(False)


def _bars(axis, values, labels: list[str], title: str, *, color: str) -> None:
    for position, value in enumerate(values):
        if value is None:
            axis.annotate("N/A", (position, 0), xytext=(0, 6), textcoords="offset points", ha="center", fontsize=8)
        else:
            axis.bar(position, value, color=color, width=0.56)
            if value == 0:
                axis.annotate("0", (position, 0), xytext=(0, 6), textcoords="offset points", ha="center", fontsize=8)
    axis.set_xticks(range(len(labels)), labels, rotation=20, ha="right")
    axis.set_ylim(bottom=0)
    _decorate(axis, title)


def _save(fig, path: Path) -> None:
    try:
        fig.savefig(path, dpi=200, facecolor="white", bbox_inches="tight")
    finally:
        plt.close(fig)


def _comparison(groups, labels, path: Path) -> None:
    fig, axes = plt.subplots(1, 3, figsize=(12, 3.6), layout="constrained")
    token_totals = [g["total_tokens"] if g["completed_trials"] else None for g in groups]
    costs = [g["estimated_cost_usd"] for g in groups]
    for axis, title, values, color in zip(
        axes,
        ("Pass@1", "Recorded token total", "Estimated cost (USD)"),
        ([g["pass"]["overall"]["pass_at_1"] for g in groups], token_totals, costs),
        _COLORS,
    ):
        _bars(axis, values, labels, title, color=color)
    axes[0].set_ylim(0, 1.04)
    axes[0].yaxis.set_major_formatter(PercentFormatter(1))
    axes[1].yaxis.set_major_locator(MaxNLocator(integer=True, nbins=5))
    for axis, values in zip(axes[1:], (token_totals, costs), strict=True):
        if not any(values):
            axis.set_yticks([0], ["0"])
    _save(fig, path)


def _tiers(groups, labels, path: Path) -> None:
    fig, axis = plt.subplots(figsize=(7.2, 4), layout="constrained")
    positions = range(len(labels))
    bottom = [0] * len(labels)
    for tier, color in zip(TIERS, _COLORS, strict=True):
        counts = [group["tier_counts"][tier] for group in groups]
        bars = axis.bar(positions, counts, bottom=bottom, color=color, width=0.55, label=_TIER_LABELS[tier])
        axis.bar_label(bars, labels=[str(count) if count else "" for count in counts],
                       label_type="center", color="white" if tier in {"L0", "L1", "unsolved"} else "#16202C")
        bottom = [total + count for total, count in zip(bottom, counts, strict=True)]
    axis.set_xticks(positions, labels)
    axis.set_ylabel("Completed trials")
    axis.yaxis.set_major_locator(MaxNLocator(integer=True))
    axis.legend(loc="upper center", bbox_to_anchor=(0.5, -0.1), ncol=5, frameon=False)
    _decorate(axis, "Proof and counterexample outcomes")
    _save(fig, path)


def _errors(groups, labels, path: Path) -> None:
    fig, axis = plt.subplots(figsize=(8.5, 4.8), layout="constrained")
    width = 0.78 / len(groups)
    positions = range(len(ERROR_CATEGORIES))
    for index, (label, group, color) in enumerate(zip(labels, groups, _COLORS)):
        centers = [position + (index - (len(groups) - 1) / 2) * width for position in positions]
        axis.barh(centers, [group["error_taxonomy"][key] for key in ERROR_CATEGORIES],
                  height=width, label=label, color=color)
    axis.set_yticks(positions, [category.replace("_", " ") for category in ERROR_CATEGORIES])
    axis.invert_yaxis()
    axis.set_xlabel("Classified events")
    axis.set_xlim(left=0)
    axis.xaxis.set_major_locator(MaxNLocator(integer=True))
    axis.grid(axis="x", color="#E1E5EA", linewidth=0.7)
    axis.set_axisbelow(True)
    axis.spines[["top", "right"]].set_visible(False)
    axis.set_title("Observed failure categories", loc="left", fontweight="bold")
    axis.legend(loc="upper center", bbox_to_anchor=(0.5, -0.14), ncol=min(len(groups), 3), frameon=False)
    _save(fig, path)


def _pct(value) -> str:
    return "—" if value is None else f"{value:.1%}"


def _number(value, digits: int = 3) -> str:
    return "—" if value is None else f"{value:,.{digits}f}"


def _markdown(summary: dict, groups: list[dict], filenames: list[str]) -> str:
    lines = ["# Lean 4 evaluation", "", f"Run status **{summary['status']}**", "",
             f"Compiler `{summary['lean_version']}`", "",
             "| Group | Completed / planned trials | Model configuration |",
             "|---|---:|---|"]
    for group in groups:
        mode = group["mode"]
        models = ", ".join(f"{tier} `{model}`" for tier, model in group["backend_models"].items()) or "None"
        lines.append(f"| {_MODES[mode]} | {group['completed_trials']}/{group['planned_trials']} | {models} |")
    lines += ["", "## Proof success by difficulty", "",
              "| Group | Difficulty | Eligible / planned problems | Pass@1 | k | Pass@k |",
              "|---|---|---:|---:|---:|---:|"]
    for group in groups:
        for difficulty in ("overall", *DIFFICULTIES):
            entry = group["pass"][difficulty]
            lines.append(f"| {_MODES[group['mode']]} | {difficulty} | "
                         f"{entry['problems_evaluated']}/{entry['problems_planned']} | "
                         f"{_pct(entry['pass_at_1'])} | {group['k']} | {_pct(entry['pass_at_k'])} |")
    lines += ["", "Both pass rates use proof tasks with at least k completed trials. "
              "Pass@1 averages per-problem success fractions. Pass@k samples k trials without replacement.",
              "", "## Repair, usage and cost", "",
              "| Group | Mean repair rounds | Mean wall time (s) | Model calls | Recorded tokens | Mean tokens/trial | Calls without usage | Prompt characters saved | Estimated USD |",
              "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for g in groups:
        lines.append(f"| {_MODES[g['mode']]} | {_number(g['mean_repair_rounds'])} | {_number(g['mean_elapsed_seconds'])} | "
                     f"{g['model_calls']} | {g['total_tokens']:,} | {_number(g['mean_tokens'], 1)} | "
                     f"{g['calls_missing_token_usage']} | {_pct(g['context_compression_ratio'])} | "
                     f"{_number(g['estimated_cost_usd'], 6)} |")
    lines += ["", "Repair rounds count model calls after the first. Wall time covers the invocation that completed "
              "each trial. Prompt savings compare the assembled prompts with the workflow’s full-history reference "
              "in characters. Estimated cost requires recorded token usage and a supplied rate for every model call.",
              "", "## False-conjecture traps", "",
              "| Group | Intercepts / completed traps | Intercept rate | Falsification time (s) | Methods | Potential model rounds avoided (upper bound) |",
              "|---|---:|---:|---:|---|---:|"]
    for g in groups:
        traps = g["false_traps"]
        methods = ", ".join(f"{name} ({count})" for name, count in traps["counterexample_methods"].items()) or "—"
        lines.append(f"| {_MODES[g['mode']]} | {traps['early_intercepts']}/{traps['trials']} | "
                     f"{_pct(traps['early_intercept_rate'])} | {traps['falsifier_total_seconds']:.4f} | {methods} | "
                     f"{traps['potential_model_rounds_avoided_upper_bound']} |")
    lines += ["", "The upper bound applies the configured model-round limit to each intercepted trap. "
              "A controlled comparison with model runs is needed to measure actual rounds saved.",
              "", "The failure chart counts individual failed candidates and top-level falsifications. "
              "A solved trial may include earlier failures. Counts reflect observed diagnostics.",
              "", "## Figures", ""]
    lines.extend(f"![{label}]({filename})" for label, filename in zip(
        ("Pass rates, tokens and cost", "Outcome levels", "Failure categories"), filenames, strict=True,
    ))
    return "\n".join(lines) + "\n"


def render_report(run_dir: Path) -> list[Path]:
    summary = json.loads((run_dir / "summary.json").read_text(encoding="utf-8"))
    groups = summary["groups"]
    keys = [mode for mode in (*ABLATION_MODES, "deterministic_only") if mode in groups]
    if summary.get("schema_version") != 1 or not keys:
        raise ValueError("Unsupported or empty evaluation summary")
    labels = [_MODES[key] for key in keys]
    ordered = [groups[key] for key in keys]
    paths = [run_dir / name for name in (
        "ablation_pass_vs_cost.png", "tier_solve_breakdown.png", "error_taxonomy.png", "EVAL_REPORT.md",
    )]
    with plt.rc_context({"font.family": "DejaVu Sans", "font.size": 10, "text.color": "#16202C",
                         "axes.labelcolor": "#16202C"}):
        _comparison(ordered, labels, paths[0])
        _tiers(ordered, labels, paths[1])
        _errors(ordered, labels, paths[2])
    paths[3].write_text(_markdown(summary, ordered, [path.name for path in paths[:3]]), encoding="utf-8")
    return paths
