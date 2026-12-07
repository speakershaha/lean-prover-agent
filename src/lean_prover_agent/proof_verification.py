"""Verify every proof file against its trusted declaration manifest."""

from pathlib import Path

from pydantic import TypeAdapter

from .audit import AuditHarness, AuditReport
from .lean_backend import LeanVerifier
from .models import LeanCheckResult, ProblemSpec


def verify_proofs(directory: Path, verifier: LeanVerifier) -> list[tuple[Path, LeanCheckResult | None, AuditReport]]:
    manifest = TypeAdapter(dict[str, ProblemSpec]).validate_json((directory / "manifest.json").read_bytes())
    files = {path.relative_to(directory).as_posix(): path for path in directory.rglob("*.lean")}
    if not files or files.keys() != manifest.keys():
        raise ValueError(f"Proof manifest coverage mismatch, missing files {sorted(manifest.keys() - files.keys())}, "
                         f"unregistered files {sorted(files.keys() - manifest.keys())}")
    auditor = AuditHarness()
    results = []
    for name, path in sorted(files.items()):
        problem = manifest[name]
        candidate = path.read_text(encoding="utf-8")
        source, audit = auditor.prepare(problem, candidate)
        check = verifier.check(source, problem.theorem_name) if source is not None else None
        if check is not None:
            auditor.finish(problem, audit, check)
            if audit.passed and source != candidate:
                check = verifier.check(candidate, problem.theorem_name)
                auditor.finish(problem, audit, check)
        results.append((path, check, audit))
    return results
