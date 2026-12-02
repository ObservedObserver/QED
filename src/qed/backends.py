"""Inspect the math packages of the interpreter that runs falsify scripts."""

from __future__ import annotations

import json
import re
import subprocess
import sys
from functools import lru_cache

from . import paths
from .proc import which

PACKAGES = ("sympy", "numpy", "python-flint", "z3-solver", "python-sat")
PYTHON_PROBE = """
import json, platform, sys
from importlib.metadata import version

packages = {}
for name in sys.argv[1:]:
    try:
        packages[name] = version(name)
    except Exception:  # An optional distribution can have unreadable metadata.
        packages[name] = None
print(json.dumps(dict(python_version=platform.python_version(), packages=packages,
                      platform=platform.system().lower() + '-' + platform.machine())))
"""


def experiment_python() -> str:
    python = paths.venv_python()
    return str(python) if python.exists() else sys.executable


def _tool_version(name, flag, timeout, include_version):
    binary = which(name)
    if binary is None:
        return None
    if not include_version:
        return "available"
    try:
        probe = subprocess.run([binary, flag], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               text=True, errors="replace", timeout=timeout, env=paths.tool_env())
    except (OSError, subprocess.TimeoutExpired):
        return "probe_failed"
    if probe.returncode:
        return "probe_failed"
    # Help can include paths and examples. Keep only the version token.
    version = re.search(r"(?:version\s+|\b(?:nauty|geng|sage)\s+v?)(\d+\.\d+[\w.-]*)",
                        probe.stdout, re.I)
    if version:
        return version[1].rstrip(".")
    return "installed"


@lru_cache(maxsize=None)
def _probe(python_exe, include_tool_versions):
    info = dict(python_version=None, platform=None, packages=dict.fromkeys(PACKAGES))
    try:
        proc = subprocess.run([python_exe, "-B", "-c", PYTHON_PROBE, *PACKAGES],
                              cwd=paths.REPO_ROOT, env=paths.tool_env({"PYTHONPATH": ""}),
                              capture_output=True, text=True, check=True, timeout=10)
        payload = json.loads(proc.stdout)
        if not isinstance(payload, dict) or not isinstance(payload.get("packages"), dict):
            raise ValueError("invalid backend metadata")
        for key in ("python_version", "platform"):
            info[key] = payload.get(key)
        for name in PACKAGES:
            version = payload["packages"].get(name)
            if isinstance(version, str) and version:
                info["packages"][name] = version if re.fullmatch(r"[\w.+!-]+", version) else "installed"
    except (OSError, subprocess.SubprocessError, ValueError):
        info["python_probe"] = "probe_failed"
    info["tools"] = {"geng": _tool_version("geng", "-help", 2, include_tool_versions),
                     "sage": _tool_version("sage", "--version", 5, include_tool_versions)}
    return info


def probe_backends(python_exe: str | None = None, *, include_tool_versions: bool = True) -> dict:
    return _probe(python_exe or experiment_python(), include_tool_versions)
