"""HTTP GET that works on stock macOS Pythons without a CA bundle: prefer curl, fall back to urllib."""

from __future__ import annotations

import shutil
import subprocess
import urllib.request

UA = "qed-cli"


def fetch(url: str, timeout: int = 60, headers: dict[str, str] | None = None) -> bytes:
    headers = headers or {}
    if shutil.which("curl"):
        cmd = ["curl", "-sSfL", "--max-time", str(timeout), "-A", UA]
        for key, value in headers.items():
            cmd.extend(["-H", f"{key}: {value}"])
        p = subprocess.run([*cmd, url], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if p.returncode != 0:
            raise RuntimeError(f"GET {url} failed: {p.stderr.decode(errors='replace').strip() or p.returncode}")
        return p.stdout
    request = urllib.request.Request(url, headers={"User-Agent": UA})
    for key, value in headers.items():
        request.add_unredirected_header(key, value)
    with urllib.request.urlopen(request, timeout=timeout) as response:
        return response.read()
