"""Manage the precompiled Mathlib cache shared by research workspaces."""

from __future__ import annotations

import json
import os
import re
import shutil
import sys
import time
from pathlib import Path

from . import paths
from .proc import Result, file_lock, run
from .runtime import atomic_write


def cache_scope(base: Path) -> list[str]:
    path = base / ".qed-cache-scope"
    return path.read_text().split() if path.is_file() else []


def check_disk_space(target: Path, needed_gib: float) -> None:
    if os.environ.get("QED_SKIP_DISK_CHECK") == "1":
        return
    directory = target.absolute()
    while not directory.is_dir():
        directory = directory.parent
    free = shutil.disk_usage(directory).free / (1024 ** 3)
    if free < needed_gib:
        raise ValueError(f"{free:.2f} GiB free, {needed_gib:.1f} GiB needed. Use --profile quick, "
                         "--skip lean, or QED_SKIP_DISK_CHECK=1.")


def check_cache_space(base: Path, modules: list[str] | None) -> None:
    have = cache_scope(base)
    if (base / ".lake/packages/mathlib").is_dir() and ("Mathlib" in have or (modules and set(modules) <= set(have))):
        return
    check_disk_space(base, 6.0 if modules and "Mathlib" not in modules else 11.0)


def download_mathlib_cache(base: Path, modules: list[str] | None, *, quiet: bool,
                           log_path: Path | None = None, timeout: int = 4 * 3600) -> Result:
    log_path = log_path or paths.qed_home() / "mathlib-cache.log"
    with file_lock(base / ".lake/qed-audit.lock"):
        log_path.parent.mkdir(parents=True, exist_ok=True)
        with log_path.open("a") as log:
            started = time.monotonic()
            last = float("-inf")
            tty = sys.stdout.isatty()

            def progress(line):
                nonlocal last
                print(line, file=log, flush=True)
                now = time.monotonic()
                if quiet or now - last < (0.25 if tty else 10):
                    return
                last = now
                mins, secs = divmod(int(now - started), 60)
                prefix = "\r\033[K" if tty else ""
                print(f"{prefix}    [{mins:02}:{secs:02}] {line}", end="" if tty else "\n", flush=True)

            result = run(["lake", "exe", "cache", "get", *(modules or [])], cwd=base, timeout=timeout,
                         on_output=progress, combine_stderr=True)
        if result.ok:
            have = set(cache_scope(base)) | set(modules or [])
            scope = ["Mathlib"] if not modules or "Mathlib" in have else sorted(have)
            atomic_write(base / ".qed-cache-scope", "\n".join(scope) + "\n")
        if not quiet:
            prefix = "\r\033[K" if tty else ""
            print(f"{prefix}    Cache {'downloaded' if result.ok else 'download failed'} in {result.seconds:.1f}s ({log_path})")
        return result


def cache_status(base: Path) -> dict:
    toolchain = base / "lean-toolchain"
    rev = None
    manifest = base / "lake-manifest.json"
    try:
        data = json.loads(manifest.read_text())
    except (OSError, ValueError):
        data = {}
    packages = data.get("packages") if isinstance(data, dict) else None
    if isinstance(packages, list):
        for pkg in packages:
            if isinstance(pkg, dict) and pkg.get("name") == "mathlib":
                rev = pkg.get("rev") or pkg.get("inputRev")
                break
    scope = cache_scope(base)
    return dict(lean_base=str(base), exists=(base / "lakefile.toml").is_file(),
                lean_toolchain=toolchain.read_text().strip() if toolchain.is_file() else None,
                mathlib_rev=rev, scope=scope, is_full="Mathlib" in scope,
                olean_count=sum(1 for _ in (base / ".lake/packages/mathlib").rglob("*.olean")))


def _cache_get(base, args):
    if not (base / "lakefile.toml").is_file():
        return {"ok": False, "error": "no shared Lean project; run qed setup first"}, 2
    if not args.modules and not args.all:
        return {"ok": False, "error": "specify modules or --all"}, 2
    for name in args.modules:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", name):
            return {"ok": False, "error": f"invalid module name: {name}"}, 2
    if args.all and "Mathlib" not in cache_scope(base):
        check_disk_space(base, 11.0)
    result = download_mathlib_cache(base, None if args.all else args.modules, quiet=args.json)
    report = {"ok": result.ok, "scope": cache_scope(base)}
    if not result.ok:
        report["error"] = result.text.strip()[-2000:] or f"lake exited {result.rc}"
    return report, 0 if result.ok else 1


def cmd_cache(args) -> int:
    base = paths.lean_base()
    try:
        if args.action == "status":
            report, rc = cache_status(base), 0
        else:
            report, rc = _cache_get(base, args)
    except (OSError, ValueError) as exc:
        report, rc = {"ok": False, "error": str(exc)}, 1
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        for key, value in report.items():
            print(f"{key}: {value}")
    return rc
