"""Capture, publish, and verify the files referenced by a falsify report."""

from __future__ import annotations

import hashlib
import json
import os
import re
import stat
import tempfile
from contextlib import ExitStack
from dataclasses import dataclass
from pathlib import Path, PureWindowsPath

from . import paths
from .proc import file_lock
from .runtime import atomic_write


def digest(data):
    return "sha256:" + hashlib.sha256(data).hexdigest()


def _relative(name, *, allow_dot=False):
    if not isinstance(name, str) or not name or "\0" in name or "\\" in name:
        raise ValueError(f"invalid relative path: {name!r}")
    path = Path(name)
    if path.anchor or PureWindowsPath(name).drive or (not path.parts and not allow_dot) or ".." in path.parts:
        raise ValueError(f"unsafe relative path: {name!r}")
    return path


def _validate_stage_paths(names):
    """Check for duplicate files and file/directory conflicts before writing."""
    files = {Path("script.py")}
    directories = set()
    for name in names:
        path = Path(_relative(name).as_posix().casefold())
        if path in files or path in directories or files.intersection(path.parents):
            raise ValueError(f"conflicting staged path: {name!r}")
        files.add(path)
        directories.update(path.parents)


def _stat_signature(path):
    st = os.stat(path)
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


@dataclass
class FileSnapshot:
    path: Path
    signature: tuple
    data: bytes

    @classmethod
    def capture(cls, path):
        return cls(path, _stat_signature(path), path.read_bytes())

    def changed(self):
        try:
            return _stat_signature(self.path) != self.signature or self.path.read_bytes() != self.data
        except OSError:
            return True


def capture_inputs(arguments, cwd):
    inputs = []
    for raw in arguments:
        path = Path(raw).resolve()
        if not path.is_file():
            raise ValueError(f"input is not a regular file: {raw}")
        # Preserve the spelling used to open a relative input, including symlink aliases.
        requested = Path(os.path.abspath(raw))
        if requested.is_relative_to(cwd):
            name = requested.relative_to(cwd).as_posix()
        elif path.is_relative_to(cwd):
            name = path.relative_to(cwd).as_posix()
        else:
            name = requested.name
        snapshot = FileSnapshot.capture(Path(raw))
        info = {"name": name, "staged_path": name, "original": name if Path(raw).is_absolute() else raw,
                "sha256": digest(snapshot.data), "bytes": len(snapshot.data)}
        inputs.append((info, snapshot))
    _validate_stage_paths(info["name"] for info, _ in inputs)
    return inputs


def _stage_bundle(stack, directory, log, base, report, script, inputs):
    relative = directory.relative_to(base)
    stage = Path(stack.enter_context(tempfile.TemporaryDirectory(dir=log.parent)))
    snapshots = stage / "snapshots"
    snapshots.mkdir()
    (snapshots / "script.py").write_bytes(script)
    entries = []
    for info, snapshot in inputs:
        rel = Path("inputs", info["staged_path"])
        target = snapshots / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as out:
            out.write(snapshot.data)
        entries.append(dict(info, snapshot=(relative / rel).as_posix()))
    repro = dict(report["reproducibility"], inputs=entries, bundle_dir=relative.as_posix(),
                 snapshot_script=(relative / "script.py").as_posix())
    saved = dict(report, reproducibility=repro)
    if directory == log.parent:
        moves = [(item, directory / item.name) for item in snapshots.iterdir()]
    else:
        moves = [(snapshots, directory)]
    staged_log = stage / "report.json"
    atomic_write(staged_log, json.dumps(saved, indent=2, ensure_ascii=False) + "\n")
    moves.append((staged_log, log))
    for _, dest in moves:
        if dest.exists() or dest.is_symlink():
            raise ValueError(f"bundle output already exists: {dest.name}")
    return dict(saved, logged_to=str(log)), moves


def save_bundles(report, script, inputs, bundle_dir):
    ws = paths.find_workspace()
    workspace_logs = ws / "falsify" if ws and report["label"] else None
    standalone = Path(bundle_dir).resolve() if bundle_dir else None
    with ExitStack() as stack:
        # A fixed order also handles simultaneous requests with overlapping destinations.
        locks = {d.resolve() / ".falsify.lock" for d in (workspace_logs, standalone) if d}
        for lock in sorted(locks):
            stack.enter_context(file_lock(lock))
        destinations = []
        if standalone:
            destinations.append((standalone, standalone / "report.json", standalone))
        if workspace_logs:
            prefixes = (re.fullmatch(r"(\d+)-.*\.(?:json|bundle)", p.name) for p in workspace_logs.iterdir())
            number = max((int(m[1]) for m in prefixes if m), default=0) + 1
            slug = re.sub(r"[^a-zA-Z0-9]+", "-", report["label"]).strip("-").lower()[:40] or "run"
            stem = f"{number:03d}-{slug}"
            destinations.append((workspace_logs / (stem + ".bundle"), workspace_logs / (stem + ".json"), ws))

        staged = [_stage_bundle(stack, *destination, report, script, inputs) for destination in destinations]
        with ExitStack() as rollback:
            for _, moves in staged:
                for item, dest in moves:
                    item.rename(dest)
                    rollback.callback(dest.rename, item)
            rollback.pop_all()
        return staged[0][0] if staged else report


def locate_log(ref):
    log = Path(ref)
    if not log.exists() and not log.is_absolute():
        ws = paths.find_workspace()
        if ws:
            log = ws / log
    if log.is_dir():
        if log.suffix == ".bundle" and not (log / "report.json").exists():
            log = log.with_suffix(".json")
        else:
            log = log / "report.json"
    return log.parent.resolve() / log.name


def _verified_bytes(base, owner, name, expected):
    source = (base / _relative(name)).resolve()
    if owner not in source.parents:
        raise ValueError(f"missing or unsafe snapshot: {name!r}")
    relative = source.relative_to(owner)
    # Read through directory descriptors so a link substituted after resolve()
    # cannot redirect the open. O_NONBLOCK also permits checking a FIFO safely.
    directory_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    with ExitStack() as stack:
        parent = os.open(owner, directory_flags)
        stack.callback(os.close, parent)
        for component in relative.parts[:-1]:
            parent = os.open(component, directory_flags, dir_fd=parent)
            stack.callback(os.close, parent)
        fd = os.open(relative.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
        stack.callback(os.close, fd)
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError(f"missing or unsafe snapshot: {name!r}")
        with os.fdopen(fd, "rb", closefd=False) as snapshot:
            data = snapshot.read()
    if digest(data) != expected:
        raise ValueError(f"SHA-256 mismatch: {name!r}")
    return data


def stage_verified(log, repro, directory):
    """Only stage bytes that were read and hashed together."""
    declared = repro.get("bundle_dir")
    if log.name == "report.json":
        base = owner = log.parent.resolve()
        if declared is None:
            declared = "."
    else:
        base = log.parent.parent
        owner = log.with_suffix(".bundle")
        if owner.is_symlink() or not owner.is_dir():
            raise ValueError("missing or unsafe owning bundle directory")
    declared_owner = base / _relative(declared, allow_dot=True)
    if declared_owner != owner or declared_owner.resolve(strict=True) != owner:
        raise ValueError("bundle_dir does not match the owning bundle directory")
    data = _verified_bytes(base, owner, repro["snapshot_script"], repro["script_sha256"])
    (directory / "script.py").write_bytes(data)
    inputs = repro["inputs"]
    if not isinstance(inputs, list):
        raise ValueError("invalid snapshot input list")
    _validate_stage_paths(entry["staged_path"] for entry in inputs)
    for entry in inputs:
        data = _verified_bytes(base, owner, entry["snapshot"], entry["sha256"])
        target = directory / _relative(entry["staged_path"])
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as out:
            out.write(data)
