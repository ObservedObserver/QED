"""`qed falsify`: cheap counterexample search before investing in a proof.

Two modes, both run inside the QED Python environment (SymPy + NumPy available):

  quick mode   qed falsify --forall "n=range(1,60)" --forall "k=range(0,n+1)" \
                           --claim "comb(n,k) <= 2**n // 2"
  script mode  qed falsify path/to/script.py      (uses the `qed_falsify` helper module)

The verdict is one of: counterexample_found | no_counterexample | undefined | error | timeout.
"No counterexample" is evidence, never proof — the report says exactly how many cases were checked.
"""

from __future__ import annotations

import json
import re
import sys
import tempfile
import time
from pathlib import Path

from . import paths
from .proc import default_falsify_memory_mb, file_lock, run

MARK = "QED_FALSIFY_RESULT "

QUICK_TEMPLATE = '''\
import itertools, math, fractions, random
from math import *
from fractions import Fraction
from itertools import combinations, permutations, product
from qed_falsify import forall
{setup}
forall({domains!r}, {claim!r}, where={where!r}, max_counterexamples={maxc}, env=globals())
'''


def _python() -> str:
    py = paths.venv_python()
    return str(py) if py.exists() else sys.executable


def cmd_falsify(args) -> int:
    helper_dir = str(Path(__file__).resolve().parent / "pylib")
    t0 = time.time()
    if args.script:
        script = Path(args.script).resolve()
        if not script.exists():
            print(f"qed falsify: no such script: {script}")
            return 2
        mode, cwd, tmp = "script", script.parent, None
    else:
        if not args.claim or not args.forall:
            print("qed falsify: give a script, or --forall VAR=ITERABLE (repeatable) together with --claim EXPR")
            return 2
        domains = []
        for spec in args.forall:
            if "=" not in spec:
                print(f"qed falsify: --forall expects VAR=ITERABLE, got {spec!r}")
                return 2
            var, it = spec.split("=", 1)
            domains.append((var.strip(), it.strip()))
        tmp = tempfile.NamedTemporaryFile("w", suffix=".py", delete=False)
        tmp.write(QUICK_TEMPLATE.format(setup=args.setup_code or "", domains=domains, claim=args.claim,
                                        where=args.where, maxc=args.max_counterexamples))
        tmp.close()
        script, mode, cwd = Path(tmp.name), "quick", Path.cwd()
    r = run([_python(), str(script)], cwd=cwd, timeout=args.timeout,
            env={"PYTHONPATH": helper_dir, "PYTHONDONTWRITEBYTECODE": "1"},
            max_rss_mb=default_falsify_memory_mb())
    if tmp:
        Path(tmp.name).unlink(missing_ok=True)

    result = None
    plain = []
    for line in r.out.splitlines():
        if line.startswith(MARK):
            result = json.loads(line[len(MARK):])
        else:
            plain.append(line)
    data = result or {}
    clean_cxs = []
    undefs = list(data.get("undefined") or [])
    errs = data.get("errors") or []
    for cx in data.get("counterexamples") or []:
        if isinstance(cx, dict) and "_error" in cx:
            undefs.append(cx)
        else:
            clean_cxs.append(cx)
    if r.timed_out:
        verdict = "timeout"
    elif errs or (r.rc != 0 and not clean_cxs):
        verdict = "error"
    elif clean_cxs:
        verdict = "counterexample_found"
    elif undefs:
        verdict = "undefined"
    elif result is not None:
        verdict = "no_counterexample"
    else:
        # A script that reports nothing structured: fall back to its own convention.
        verdict = "counterexample_found" if re.search(r"^COUNTEREXAMPLE", r.out, re.M) else "no_counterexample"
    report = {"verdict": verdict, "mode": mode, "label": args.label,
              "claim": args.claim if mode == "quick" else None,
              "domains": args.forall if mode == "quick" else None, "where": args.where if mode == "quick" else None,
              "script": str(args.script) if args.script else None,
              "checked": data.get("checked"), "skipped": data.get("skipped"),
              "counterexamples": clean_cxs, "undefined": undefs, "errors": errs,
              "exhausted": data.get("exhausted"),
              "stdout": "\n".join(plain)[-4000:], "stderr": r.err[-3000:] if verdict in ("error", "timeout") else "",
              "seconds": round(time.time() - t0, 2),
              "note": "No counterexample in the tested range is evidence, not a proof."
              if verdict == "no_counterexample" else ""}

    ws = paths.find_workspace()
    if ws and args.label:
        d = ws / "falsify"
        d.mkdir(exist_ok=True)
        with file_lock(d / ".falsify.lock"):
            n = len(list(d.glob("*.json"))) + 1
            slug = re.sub(r"[^a-zA-Z0-9]+", "-", args.label).strip("-").lower()[:40]
            log_path = d / f"{n:03d}-{slug}.json"
            log_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
            report["logged_to"] = str(log_path)

    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(f"falsify: {verdict.upper()}  ({report['seconds']}s"
              + (f", {report['checked']} cases checked" if report["checked"] is not None else "") + ")")
        for label, entries in (("counterexample", clean_cxs), ("undefined", undefs), ("error", errs)):
            for entry in entries:
                print(f"  {label}: {entry}")
        if report["stdout"].strip():
            print(report["stdout"].rstrip())
        if report["stderr"].strip():
            print(report["stderr"].rstrip())
        if report["note"]:
            print("  note: " + report["note"])
    return {"counterexample_found": 1, "no_counterexample": 0}.get(verdict, 2)
