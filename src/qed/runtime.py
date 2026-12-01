"""Runtime bundles, install records and ownership of CLI links."""

from __future__ import annotations

import fnmatch
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from . import paths

BUNDLE = ("bin", "src", "skills", "templates", "package.json", "LICENSE", "README.md")
IGNORE = ("__pycache__", "*.py[cod]", ".DS_Store")


def runtime_mode() -> str:
    return "repo" if (paths.REPO_ROOT / ".git").exists() else "app"


def read_manifest() -> dict:
    try:
        data = json.loads(paths.install_manifest().read_text())
    except (OSError, ValueError):
        return {}
    if not isinstance(data, dict):
        return {}
    if "skills" in data:
        records = data["skills"]
        data["skills"] = {
            dest: record for dest, record in records.items()
            if isinstance(record, dict) and all(isinstance(record.get(key), str) and record[key]
                                                for key in ("harness", "skill", "hash"))
        } if isinstance(records, dict) else {}
    if "shell_profiles" in data:
        profiles = data["shell_profiles"]
        data["shell_profiles"] = ([p for p in profiles if isinstance(p, str) and p.strip()]
                                  if isinstance(profiles, list) else [])
    if not isinstance(data.get("skills_managed_externally"), bool):
        data.pop("skills_managed_externally", None)
    return data


def atomic_write(path: Path, text: str) -> None:
    with tempfile.NamedTemporaryFile(dir=path.parent, mode="w", delete=False) as f:
        tmp = Path(f.name)
        try:
            f.write(text)
            f.close()
            os.replace(tmp, path)
        finally:
            tmp.unlink(missing_ok=True)


def _hash_paths(root, entries, ignore_names):
    digest = hashlib.sha256()
    for path in sorted(entries):
        rel = path.relative_to(root)
        if any(fnmatch.fnmatch(part, pat) for part in rel.parts for pat in ignore_names):
            continue
        if path.is_symlink():
            content = b"L" + os.fsencode(os.readlink(path))
        elif path.is_file():
            launcher = rel.as_posix() in ("bin/qed", "bin/qed.js")
            mode = b"X" if launcher or (rel.parts[0] == "bin" and path.stat().st_mode & 0o111) else b"F"
            content = mode + hashlib.sha256(path.read_bytes()).digest()
        elif path.is_dir():
            content = b"D"
        else:
            continue
        digest.update(os.fsencode(rel.as_posix()) + b"\0" + hashlib.sha256(content).digest())
    return "sha256:" + digest.hexdigest()


def tree_hash(root: Path, ignore_names=IGNORE) -> str:
    return _hash_paths(root, root.rglob("*"), ignore_names)


def bundle_hash(root: Path) -> str:
    entries = []
    for name in BUNDLE:
        child = root / name
        entries.append(child)
        if child.is_dir():
            entries.extend(child.rglob("*"))
    return _hash_paths(root, entries, IGNORE)


def remove_path(path: Path) -> None:
    if path.is_symlink() or not path.is_dir():
        path.unlink(missing_ok=True)
        return

    def retry_removal(operation, name, error):
        if not isinstance(error, PermissionError) or operation not in (os.unlink, os.rmdir):
            raise error
        parent = Path(name).parent
        if not parent.is_relative_to(path):
            raise error
        parent.chmod(parent.stat().st_mode | 0o700)
        operation(name)

    try:
        if sys.version_info >= (3, 12):
            shutil.rmtree(path, onexc=retry_removal)
        else:
            shutil.rmtree(path, onerror=lambda op, name, info: retry_removal(op, name, info[1]))
    except PermissionError:
        # A directory may be unreadable even before rmtree reaches its children.
        path.chmod(path.stat().st_mode | 0o700)
        for parent, dirs, _ in os.walk(path):
            for name in dirs:
                child = Path(parent) / name
                if not child.is_symlink():
                    child.chmod(child.stat().st_mode | 0o700)
        shutil.rmtree(path)


def is_qed_link(path: Path) -> bool:
    if not path.is_symlink():
        return False
    try:
        resolved = path.resolve()
        if any(resolved.is_relative_to(root.resolve()) for root in (paths.app_dir(), paths.REPO_ROOT, paths.tools_bin())):
            return True
        if path.exists():
            return (resolved.name in ("qed", "qed.js") and resolved.parent.name == "bin"
                    and (resolved.parent.parent / "src/qed/__init__.py").is_file())
    except (OSError, RuntimeError):
        if path.exists():
            return False
    raw = os.readlink(path)
    return (raw.endswith(("/bin/qed", "/bin/qed.js"))
            and any(marker in raw for marker in ("/.qed/", "/qed-agents/", "/QED/bin/qed")))


def working_qed(candidate: str | None) -> bool:
    if not candidate:
        return False
    try:
        probe = subprocess.run([candidate, "--version"], stdin=subprocess.DEVNULL, capture_output=True, timeout=5)
        return probe.returncode == 0 and probe.stdout.startswith(b"qed ")
    except (OSError, subprocess.TimeoutExpired):
        return False
