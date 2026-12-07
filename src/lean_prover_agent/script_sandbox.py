"""Local Linux worker for explicitly supplied falsification scripts."""

from __future__ import annotations

import ctypes
import errno
import json
import math
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

_MAX_SCRIPT = 64 * 1024
_MAX_OUTPUT = 16 * 1024


def _invalid_constant(value: str):
    raise ValueError(f"Invalid JSON constant: {value}")


def run_sandboxed_script(script: str, timeout_seconds: float):
    if not math.isfinite(timeout_seconds) or timeout_seconds <= 0:
        raise ValueError("Script timeout must be finite and positive")
    if sys.platform != "linux" or len(script.encode("utf-8")) > _MAX_SCRIPT:
        return "untranslatable", None
    with TemporaryDirectory(prefix="lean-falsifier-") as directory:
        with (Path(directory) / "output").open("w+b") as output:
            try:
                child = subprocess.run(
                    [sys.executable, "-I", str(Path(__file__).resolve()), str(math.ceil(timeout_seconds))],
                    input=script.encode("utf-8"), stdout=output, stderr=subprocess.DEVNULL,
                    env={"LC_ALL": "C.UTF-8"}, cwd=directory, timeout=timeout_seconds,
                )
            except subprocess.TimeoutExpired:
                return "timeout", None
            except OSError:
                return "untranslatable", None
            if child.returncode:
                return "untranslatable", None
            output.seek(0)
            witnesses = [line.removeprefix("COUNTEREXAMPLE: ") for line in
                         output.read(_MAX_OUTPUT).decode("utf-8", errors="replace").splitlines()
                         if line.startswith("COUNTEREXAMPLE: ")]
    if not witnesses:
        return "passed_checks", None
    if len(witnesses) != 1:
        return "untranslatable", None
    try:
        witness = json.loads(witnesses[0], parse_constant=_invalid_constant)
    except (ValueError, RecursionError):
        return "untranslatable", None
    if isinstance(witness, dict):
        return "counterexample_found", witness
    return "untranslatable", None


def _restrict_worker() -> None:
    lib = ctypes.CDLL("libseccomp.so.2")
    lib.seccomp_init.argtypes = [ctypes.c_uint32]
    lib.seccomp_init.restype = ctypes.c_void_p
    lib.seccomp_syscall_resolve_name.argtypes = [ctypes.c_char_p]
    lib.seccomp_rule_add.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_int, ctypes.c_uint]
    lib.seccomp_load.argtypes = [ctypes.c_void_p]
    lib.seccomp_release.argtypes = [ctypes.c_void_p]
    context = lib.seccomp_init(0x00050000 | errno.EPERM)
    if not context:
        raise RuntimeError("Cannot initialize seccomp")
    # Keep computation and writes to inherited output descriptors. No pathname,
    # process creation, network, IPC, or executable-loading syscalls are allowed.
    try:
        for syscall in (
            "write", "writev", "close", "brk", "mmap", "munmap", "mremap", "mprotect",
            "madvise", "futex", "clock_gettime", "gettimeofday", "getrandom",
            "rt_sigaction", "rt_sigprocmask", "rt_sigreturn", "sigaltstack",
            "exit", "exit_group",
        ):
            number = lib.seccomp_syscall_resolve_name(syscall.encode("ascii"))
            if number < 0 or lib.seccomp_rule_add(context, 0x7FFF0000, number, 0):
                raise RuntimeError(f"Cannot permit {syscall}")
        if lib.seccomp_load(context):
            raise RuntimeError("Cannot load seccomp policy")
    finally:
        lib.seccomp_release(context)


def _worker() -> None:
    import resource

    # Import trusted modules before blocking filesystem access.
    import fractions
    import random
    import socket
    import sympy

    script = sys.stdin.buffer.read(_MAX_SCRIPT + 1)
    if len(script) > _MAX_SCRIPT:
        raise ValueError("Script exceeds the input limit")
    resource.setrlimit(resource.RLIMIT_FSIZE, (_MAX_OUTPUT, _MAX_OUTPUT))
    memory_limit = 512 * 1024 * 1024
    resource.setrlimit(resource.RLIMIT_AS, (memory_limit, memory_limit))
    cpu_limit = int(sys.argv[1]) + 1
    resource.setrlimit(resource.RLIMIT_CPU, (cpu_limit, cpu_limit))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    _restrict_worker()
    exec(compile(script, "<falsification script>", "exec"),
         {"fractions": fractions, "random": random, "socket": socket,
          "sympy": sympy, "__name__": "__main__"})


if __name__ == "__main__":
    _worker()
