"""Subprocess helper with wall-clock timeouts and captured output."""

from __future__ import annotations

import contextlib
import fcntl
import os
import shutil
import signal
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

from .paths import tool_env


@dataclass
class Result:
    cmd: list
    rc: int
    out: str
    err: str
    seconds: float
    timed_out: bool = False

    @property
    def ok(self) -> bool:
        return self.rc == 0 and not self.timed_out

    @property
    def text(self) -> str:
        return (self.out or "") + (("\n" + self.err) if self.err else "")


def which(name: str) -> str | None:
    return shutil.which(name, path=tool_env()["PATH"])


def run(cmd, cwd: Path | str | None = None, timeout: float | None = None,
        env: dict | None = None, stdin: str | None = None) -> Result:
    cmd = [str(c) for c in cmd]
    t0 = time.time()
    try:
        p = subprocess.Popen(
            cmd, cwd=str(cwd) if cwd else None, env=tool_env(env),
            stdin=subprocess.PIPE if stdin is not None else subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            errors="replace", start_new_session=True,
        )
    except FileNotFoundError as e:
        return Result(cmd, 127, "", f"command not found: {e.filename}", 0.0)
    try:
        out, err = p.communicate(stdin, timeout=timeout)
        return Result(cmd, p.returncode, out, err, time.time() - t0)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            p.kill()
        out, err = p.communicate()
        return Result(cmd, -9, out or "", err or "", time.time() - t0, timed_out=True)


def stream(cmd, cwd: Path | str | None = None, env: dict | None = None) -> int:
    """Run a command with inherited stdio (for long installs the user should see)."""
    try:
        return subprocess.call([str(c) for c in cmd], cwd=str(cwd) if cwd else None,
                               env=tool_env(env))
    except FileNotFoundError:
        return 127


@contextlib.contextmanager
def file_lock(path: Path):
    """Exclusive advisory lock. Serializes audits of one project and writes to one ledger,
    so that parallel agents cannot delete each other's build outputs or lose ledger entries."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as fh:
        fcntl.flock(fh, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(fh, fcntl.LOCK_UN)
