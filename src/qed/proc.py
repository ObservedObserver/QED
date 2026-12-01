"""Subprocess helper with wall-clock timeouts, bounded memory budgets, and RSS watchdogs."""

from __future__ import annotations

import contextlib
import fcntl
import os
import re
import selectors
import shutil
import signal
import subprocess
import sys
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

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


def _darwin_group_rss(pgid: int) -> int:
    """Sample just our child's group on macOS hosts that disallow executing ps."""
    import ctypes

    class RUsageV0(ctypes.Structure):
        # Darwin sys/resource.h, struct rusage_info_v0 (RUSAGE_INFO_V0).
        _fields_ = [("uuid", ctypes.c_ubyte * 16)] + [
            (field, ctypes.c_uint64) for field in (
                "user_time", "system_time", "pkg_idle_wkups", "interrupt_wkups", "pageins",
                "wired_size", "resident_size", "phys_footprint", "proc_start_abstime", "proc_exit_abstime",
            )
        ]

    lib = ctypes.CDLL("/usr/lib/libproc.dylib")
    lib.proc_listpids.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_int]
    lib.proc_listpids.restype = ctypes.c_int
    lib.proc_pid_rusage.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p]
    lib.proc_pid_rusage.restype = ctypes.c_int
    group_only = 2  # PROC_PGRP_ONLY in sys/proc_info.h
    size = lib.proc_listpids(group_only, pgid, None, 0)
    pid_size = ctypes.sizeof(ctypes.c_int)
    pids = (ctypes.c_int * (max(size, 0) // pid_size + 16))()
    size = lib.proc_listpids(group_only, pgid, pids, ctypes.sizeof(pids))
    rss = 0
    for pid in pids[:max(size, 0) // pid_size]:
        usage = RUsageV0()
        if lib.proc_pid_rusage(pid, 0, ctypes.byref(usage)) == 0:
            rss += usage.resident_size
    return rss // (1024 ** 2)


def pgid_rss_mb(pgid: int) -> int:
    """Total resident memory (MiB) of all processes in process group `pgid` (macOS/Linux)."""
    try:
        out = subprocess.check_output(
            ["ps", "-eo", "pgid=,rss="],
            stderr=subprocess.DEVNULL, text=True, timeout=2.0,
        )
    except PermissionError:
        return _darwin_group_rss(pgid) if sys.platform == "darwin" else 0
    except (OSError, subprocess.SubprocessError):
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


def _monitor(p, stdin, started, timeout, max_rss_mb, poll_interval, on_output):
    """Drain both pipes even when a child writes progress without newlines."""
    streams = [s for s in (p.stdout, p.stderr) if s is not None]
    output = {s: bytearray() for s in streams}
    pending = {s: b"" for s in streams}
    ended_with_cr = set()
    data = memoryview((stdin or "").encode())
    timed_out = memory_exceeded = False
    peak = 0
    next_sample = started
    with selectors.DefaultSelector() as selector:
        for stream in streams:
            os.set_blocking(stream.fileno(), False)
            selector.register(stream, selectors.EVENT_READ)
        if p.stdin:
            if data:
                os.set_blocking(p.stdin.fileno(), False)
                selector.register(p.stdin, selectors.EVENT_WRITE)
            else:
                p.stdin.close()
        while selector.get_map() or p.poll() is None:
            now = time.monotonic()
            if timeout is not None and now - started >= timeout:
                timed_out = True
            if max_rss_mb and now >= next_sample:
                peak = max(peak, pgid_rss_mb(p.pid))
                memory_exceeded = peak > max_rss_mb
                next_sample = now + poll_interval
            if timed_out or memory_exceeded:
                _kill_pgid(p.pid)
                break
            delay = min(0.25, poll_interval)
            if timeout is not None:
                delay = min(delay, max(0, started + timeout - now))
            for key, event in selector.select(delay):
                stream = key.fileobj
                if event == selectors.EVENT_WRITE:
                    try:
                        count = os.write(key.fd, data[:4096])
                        data = data[count:]
                    except BrokenPipeError:
                        data = b""
                    if not data:
                        selector.unregister(stream)
                        stream.close()
                    continue
                try:
                    chunk = os.read(key.fd, 65536)
                except BlockingIOError:
                    continue
                if not chunk:
                    selector.unregister(stream)
                    continue
                output[stream].extend(chunk)
                if on_output:
                    # A CR finishes a progress line immediately. Treat a following
                    # LF as part of CRLF even when it arrives in the next read.
                    if stream in ended_with_cr:
                        chunk = chunk.removeprefix(b"\n")
                        ended_with_cr.remove(stream)
                    if chunk.endswith(b"\r"):
                        ended_with_cr.add(stream)
                    lines = re.split(b"\r\n|[\r\n]", pending[stream] + chunk)
                    pending[stream] = lines.pop()
                    for line in lines:
                        on_output(line.decode(errors="replace"))
    for tail in pending.values():
        if on_output and tail:
            on_output(tail.decode(errors="replace"))
    p.wait()
    return (output[p.stdout], output.get(p.stderr, b""), timed_out, memory_exceeded, peak)


@contextlib.contextmanager
def _process_group(cmd, cwd, env, **stdio):
    """Own the child group from launch through signal cleanup. Yield None for a missing command."""
    previous = {}
    p = None
    interrupted = None

    def interrupt(signum, frame):
        nonlocal interrupted
        interrupted = signum
        if p is not None:
            if signum == signal.SIGINT:
                raise KeyboardInterrupt
            raise SystemExit(128 + signum)

    try:
        if threading.current_thread() is threading.main_thread():
            for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
                previous[sig] = signal.signal(sig, interrupt)
        try:
            p = subprocess.Popen(cmd, cwd=cwd, env=tool_env(env), start_new_session=True, **stdio)
        except FileNotFoundError:
            yield None
            return
        if interrupted:
            interrupt(interrupted, None)
        yield p
    except BaseException:
        if p is not None:
            _kill_pgid(p.pid)
            p.wait()
        raise
    finally:
        for sig, handler in previous.items():
            signal.signal(sig, handler)
        if p is not None:
            for pipe in (p.stdin, p.stdout, p.stderr):
                if pipe:
                    with contextlib.suppress(OSError):
                        pipe.close()


def run(cmd, cwd: Path | str | None = None, timeout: float | None = None,
        env: dict | None = None, stdin: str | None = None,
        max_rss_mb: int | None = None, poll_interval: float = 0.35,
        on_output: Callable[[str], None] | None = None, combine_stderr: bool = False) -> Result:
    cmd = [str(c) for c in cmd]
    started = time.monotonic()
    with _process_group(cmd, cwd, env, stdin=subprocess.PIPE if stdin is not None else subprocess.DEVNULL,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT if combine_stderr else subprocess.PIPE) as p:
        if p is None:
            return Result(cmd, 127, "", f"command not found: {cmd[0]}", 0.0)
        timed_out = exceeded = False
        peak = 0
        if on_output or (max_rss_mb and max_rss_mb > 0):
            out, err, timed_out, exceeded, peak = _monitor(
                p, stdin, started, timeout, max_rss_mb, poll_interval, on_output)
        else:
            try:
                out, err = p.communicate(stdin.encode() if stdin is not None else None, timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                _kill_pgid(p.pid)
                out, err = p.communicate()
        out = out.decode(errors="replace").replace("\r\n", "\n").replace("\r", "\n")
        err = (err or b"").decode(errors="replace").replace("\r\n", "\n").replace("\r", "\n")
        if exceeded:
            err += f"\n[qed] killed process group: resident memory {peak} MiB exceeded budget {max_rss_mb} MiB (override with QED_MAX_RSS_MB)\n"
        return Result(cmd, -9 if timed_out or exceeded else p.returncode, out, err,
                      time.monotonic() - started, timed_out, exceeded, peak)


def stream(cmd, cwd: Path | str | None = None, env: dict | None = None) -> int:
    """Run a command with inherited stdio (for long installs the user should see)."""
    with _process_group(cmd, cwd, env) as p:
        return p.wait() if p is not None else 127


@contextlib.contextmanager
def file_lock(path: Path):
    """Exclusive advisory lock. Serializes audits of one project and writes to one ledger,
    so that parallel agents cannot delete each other's build outputs or lose ledger entries."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a") as fh:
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
