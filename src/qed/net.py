"""HTTP GET that works on stock macOS Pythons without a CA bundle: prefer curl, fall back to urllib."""

from __future__ import annotations

import shutil
import subprocess
import urllib.request

UA = "qed-cli"


def fetch(url: str, timeout: int = 60) -> bytes:
    if shutil.which("curl"):
        p = subprocess.run(["curl", "-sSfL", "--max-time", str(timeout), "-A", UA, url],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if p.returncode != 0:
            raise RuntimeError(f"GET {url} failed: {p.stderr.decode(errors='replace').strip() or p.returncode}")
        return p.stdout
    return urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": UA}), timeout=timeout).read()
