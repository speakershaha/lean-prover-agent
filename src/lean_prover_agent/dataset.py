from collections import Counter
from pathlib import Path

from pydantic import TypeAdapter

from .models import ProblemSpec

_BENCHMARK = TypeAdapter(list[ProblemSpec])


def load_benchmark(path: Path) -> list[ProblemSpec]:
    problems = _BENCHMARK.validate_json(path.read_bytes())
    if not problems:
        raise ValueError("Benchmark must contain at least one problem")
    counts = Counter(problem.problem_id for problem in problems)
    duplicates = [problem_id for problem_id, count in counts.items() if count > 1]
    if duplicates:
        raise ValueError(f"Duplicate problem IDs: {', '.join(duplicates)}")
    return problems
