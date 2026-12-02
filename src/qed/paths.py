"""Filesystem locations used by QED. Everything is overridable via env vars."""

from __future__ import annotations

import os
import shutil
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
TEMPLATES = REPO_ROOT / "templates"
SKILLS = REPO_ROOT / "skills"
LEAN_HELPERS = Path(__file__).resolve().parent / "lean"

WORKSPACE_DIRNAME = ".math-research"


def qed_home() -> Path:
    return Path(os.environ.get("QED_HOME", "~/.qed")).expanduser()


def app_dir() -> Path:
    return qed_home() / "app"


def install_manifest() -> Path:
    return qed_home() / "install.json"


def bin_dir() -> Path:
    return Path(os.environ.get("QED_BIN_DIR", "~/.local/bin")).expanduser()


def user_path_dirs(exclude_dirs: tuple[Path, ...] = (), *, persistent=False):
    path = os.environ.get("PATH")
    if not path:
        return
    excluded = {d.resolve() for d in exclude_dirs}
    for entry in path.split(os.pathsep):
        directory = Path(entry or ".")
        try:
            resolved = directory.resolve()
        except (OSError, RuntimeError):
            continue
        if persistent and any(p.parts[-2:] == ("node_modules", ".bin") or "_npx" in p.parts
                              or "/.claude/plugins/" in f"/{p.as_posix()}/"
                              or "/plugins/cache/" in f"/{p.as_posix()}/"
                              for p in (directory, resolved)):
            continue
        if resolved not in excluded:
            yield directory, resolved


def user_which(name: str, exclude_dirs: tuple[Path, ...] = (), *, persistent=False) -> str | None:
    for directory, _ in user_path_dirs(exclude_dirs, persistent=persistent):
        candidate = shutil.which(name, path=str(directory))
        if candidate:
            return candidate
    return None


def lean_base() -> Path:
    """Shared Lean 4 + Mathlib project. Research workspaces reuse its packages."""
    return Path(os.environ.get("QED_LEAN_BASE", str(qed_home() / "lean-base"))).expanduser()


def venv_dir() -> Path:
    return qed_home() / "venv"


def venv_python() -> Path:
    return venv_dir() / "bin" / "python"


def tools_bin() -> Path:
    return qed_home() / "bin"


def elan_bin() -> Path:
    return Path(os.environ.get("ELAN_HOME", "~/.elan")).expanduser() / "bin"


def tool_env(extra: dict | None = None) -> dict:
    """Add managed tools to PATH and unset inherited variables whose override is None."""
    env = dict(os.environ)
    prefix = [str(elan_bin()), str(tools_bin())]
    env["PATH"] = os.pathsep.join(prefix + [env.get("PATH", "")])
    if extra:
        env.update(extra)
        for key, value in extra.items():
            if value is None:
                env.pop(key)
    return env


def find_workspace(start: Path | None = None) -> Path | None:
    """Walk upwards looking for a .math-research directory."""
    cur = (start or Path.cwd()).resolve()
    for d in [cur, *cur.parents]:
        cand = d / WORKSPACE_DIRNAME
        if cand.is_dir():
            return cand
        if d.name == WORKSPACE_DIRNAME and d.is_dir():
            return d
    return None


def find_lean_project(start: Path | None = None) -> Path | None:
    """Locate the Lake project to operate on: explicit dir, cwd, or workspace/lean."""
    cur = (start or Path.cwd()).resolve()
    for d in [cur, *cur.parents]:
        if (d / "lakefile.toml").exists() or (d / "lakefile.lean").exists():
            return d
    ws = find_workspace(cur)
    if ws and (ws / "lean" / "lakefile.toml").exists():
        return ws / "lean"
    return None
