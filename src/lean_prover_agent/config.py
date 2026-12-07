from math import isfinite
from pathlib import Path, PurePosixPath
from typing import Literal

from pydantic import BaseModel, Field, model_validator


class AgentConfig(BaseModel):
    lean_mode: Literal["local", "ssh"] = "ssh"
    ssh_host: str = Field(default="lean4-prover", pattern=r"^[A-Za-z0-9_][A-Za-z0-9_.@-]*$")
    lean_project_dir: str = "/path/to/formal-conjectures"
    lean_tmp_dir: str | None = None
    lake_command: str = "lake"
    lsp_command: str = "lean-lsp-mcp"
    timeout_seconds: float = Field(default=120, gt=0)
    llm_timeout_seconds: float = Field(default=180, gt=0)
    max_retries: int = Field(default=0, ge=0)
    max_rounds: int = Field(default=3, ge=1)
    stagnation_threshold: int = Field(default=3, ge=2)
    branch_budget: int = Field(default=3, ge=1)
    escalate_after_rounds: int = Field(default=2, ge=1)
    token_prices_per_million: dict[str, float] = Field(default_factory=dict)
    cache_dir: Path = Path(".lean-agent-cache")

    @model_validator(mode="after")
    def absolute_lean_paths(self) -> "AgentConfig":
        for path in (self.lean_project_dir, self.lean_tmp_dir):
            if path is not None and not PurePosixPath(path).is_absolute():
                raise ValueError("Lean project and temporary paths must be absolute Linux paths")
        if any(not isfinite(price) or price < 0 for price in self.token_prices_per_million.values()):
            raise ValueError("Token prices must be finite and nonnegative")
        return self

    @property
    def tmp_root(self) -> str:
        return self.lean_tmp_dir or str(PurePosixPath(self.lean_project_dir).parent / "tmp_runs")
