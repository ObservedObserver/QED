"""Subprocess helper with wall-clock timeouts, bounded memory budgets, and RSS watchdogs."""

from __future__ import annotations

import contextlib
import fcntl
import os
import shutil
import signal
import subprocess
import threading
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
    memory_exceeded: bool = False
    peak_rss_mb: int = 0

    @property
    def ok(self) -> bool:
        return self.rc == 0 and not self.timed_out and not self.memory_exceeded

    @property
    def text(self) -> str:
        return (self.out or "") + (("\n" + self.err) if self.err else "")


def which(name: str) -> str | None:
    return shutil.which(name, path=tool_env()["PATH"])


def _kill_pgid(pid: int) -> None:
    try:
        os.killpg(pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        try:
            os.kill(pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass


def pgid_rss_mb(pgid: int) -> int:
    """Total resident memory (MiB) of all processes in process group `pgid` (macOS/Linux)."""
    try:
        out = subprocess.check_output(
            ["ps", "-eo", "pgid=,rss="],
            stderr=subprocess.DEVNULL, text=True, timeout=2.0,
        )
    except Exception:
        return 0
    total_kb = 0
    target = str(pgid)
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0] == target:
            try:
                total_kb += int(parts[1])
            except ValueError:
                pass
    return total_kb // 1024


def run(cmd, cwd: Path | str | None = None, timeout: float | None = None,
        env: dict | None = None, stdin: str | None = None,
        max_rss_mb: int | None = None, poll_interval: float = 0.35) -> Result:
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

    if not max_rss_mb or max_rss_mb <= 0:
        try:
            out, err = p.communicate(stdin, timeout=timeout)
            return Result(cmd, p.returncode, out, err, time.time() - t0)
        except subprocess.TimeoutExpired:
            _kill_pgid(p.pid)
            out, err = p.communicate()
            return Result(cmd, -9, out or "", err or "", time.time() - t0, timed_out=True)

    # Monitored path: drain pipes asynchronously while polling process-group RSS and wall-clock timeout.
    buf_out: list[str] = []
    buf_err: list[str] = []

    def _drain(stream, bucket):
        try:
            bucket.append(stream.read())
        except Exception:
            pass
        finally:
            try:
                stream.close()
            except Exception:
                pass

    t_out = threading.Thread(target=_drain, args=(p.stdout, buf_out), daemon=True)
    t_err = threading.Thread(target=_drain, args=(p.stderr, buf_err), daemon=True)
    t_out.start()
    t_err.start()
    if stdin is not None and p.stdin is not None:
        def _feed():
            try:
                p.stdin.write(stdin)
            except Exception:
                pass
            finally:
                try:
                    p.stdin.close()
                except Exception:
                    pass
        threading.Thread(target=_feed, daemon=True).start()

    timed_out = False
    mem_exceeded = False
    peak_rss = 0
    deadline = (t0 + timeout) if timeout is not None else None
    while True:
        rss = pgid_rss_mb(p.pid)
        if rss > peak_rss:
            peak_rss = rss
        if rss > max_rss_mb:
            mem_exceeded = True
            _kill_pgid(p.pid)
            p.wait()
            break
        wait_for = poll_interval
        if deadline is not None:
            rem = deadline - time.time()
            if rem <= 0:
                timed_out = True
                _kill_pgid(p.pid)
                p.wait()
                break
            wait_for = min(wait_for, rem)
        try:
            p.wait(timeout=wait_for)
            break
        except subprocess.TimeoutExpired:
            continue

    t_out.join(timeout=5.0)
    t_err.join(timeout=5.0)
    out = "".join(buf_out)
    err = "".join(buf_err)
    if mem_exceeded:
        note = (f"\n[qed] killed process group: resident memory {peak_rss} MiB exceeded "
                f"budget {max_rss_mb} MiB (override with QED_MAX_RSS_MB)\n")
        err = (err + note) if err else note.lstrip("\n")
    rc = -9 if (timed_out or mem_exceeded) else p.returncode
    return Result(cmd, rc, out, err, time.time() - t0,
                  timed_out=timed_out, memory_exceeded=mem_exceeded, peak_rss_mb=peak_rss)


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


def total_ram_gb() -> float | None:
    """Physical memory in GiB (macOS/Linux), or None if unavailable."""
    try:
        pages = os.sysconf("SC_PHYS_PAGES")
        size = os.sysconf("SC_PAGE_SIZE")
        if pages > 0 and size > 0:
            return (pages * size) / (1024 ** 3)
    except (AttributeError, OSError, ValueError):
        pass
    return None


def _parse_optional_limit(env_name: str) -> tuple[bool, int | None]:
    """Parse an integer MiB override env var. Returns (is_set, value_or_None)."""
    raw = os.environ.get(env_name, "").strip().lower()
    if not raw:
        return False, None
    if raw in ("0", "none", "unlimited", "off"):
        return True, None
    try:
        v = int(raw)
        return True, (v if v > 0 else None)
    except ValueError:
        return False, None


def lean_memory_mb(ram_gb: float | None = None) -> int | None:
    """Per-process memory cap (MiB) for Lean (`-M`). Always bounded by default on every host."""
    is_set, val = _parse_optional_limit("QED_LEAN_MEMORY_MB")
    if is_set:
        return val
    ram = total_ram_gb() if ram_gb is None else ram_gb
    if ram is None:
        return 5120
    if ram <= 12:
        return 4096
    if ram <= 24:
        return 5120
    if ram <= 40:
        return 6144
    if ram <= 80:
        return 8192
    return 10240


def default_build_jobs(ram_gb: float | None = None) -> int:
    """How many Lean modules `qed audit`/`qed lock` pass to one `lake build` call.

    Always bounded by default (1–4) so `lake build` cannot fan out across 16+ CPU cores
    with multi-GB Lean workers and exhaust host RAM. Override with `QED_MAX_JOBS`.
    """
    env = os.environ.get("QED_MAX_JOBS", "").strip()
    if env:
        try:
            return max(0, int(env))
        except ValueError:
            pass
    ram = total_ram_gb() if ram_gb is None else ram_gb
    if ram is None or ram <= 20:
        return 1
    if ram <= 40:
        return 2
    if ram <= 80:
        return 3
    return 4


def default_rss_budget_mb(ram_gb: float | None = None) -> int | None:
    """Process-group total RSS ceiling (MiB) for Lean/Lake builds. Always bounded by default."""
    is_set, val = _parse_optional_limit("QED_MAX_RSS_MB")
    if is_set:
        return val
    ram = total_ram_gb() if ram_gb is None else ram_gb
    if ram is None:
        return 6144
    jobs = max(1, default_build_jobs(ram))
    per = lean_memory_mb(ram) or 4096
    cap = min(int(ram * 1024 * 0.45), max(4096, jobs * per + 2048))
    return max(4096, cap)


def single_lean_rss_budget_mb(ram_gb: float | None = None) -> int | None:
    """RSS ceiling for a single Lean invocation, including memory-mapped imports."""
    is_set, val = _parse_optional_limit("QED_MAX_RSS_MB")
    if is_set:
        return val
    mem = lean_memory_mb(ram_gb)
    total = default_rss_budget_mb(ram_gb)
    if mem is None:
        return total
    if total is None:
        return mem + 1024
    return min(total, mem + 1024)


def default_falsify_memory_mb(ram_gb: float | None = None) -> int | None:
    """Process-group RSS ceiling (MiB) for `qed falsify` Python scripts."""
    is_set, val = _parse_optional_limit("QED_FALSIFY_MEMORY_MB")
    if is_set:
        return val
    per = lean_memory_mb(ram_gb) or 4096
    return min(4096, per)
