"""`qed falsify`: cheap counterexample search before investing in a proof.

Two modes, both run inside the QED Python environment (SymPy + NumPy available):

  quick mode   qed falsify --forall "n=range(1,60)" --forall "k=range(0,n+1)" \
                           --claim "comb(n,k) <= 2**n // 2"
  script mode  qed falsify path/to/script.py      (uses the `qed_falsify` helper module)

The verdict is one of: counterexample_found | no_counterexample | undefined | error | timeout.
"No counterexample" is evidence, never proof — the report says exactly how many cases were checked.
"""

from __future__ import annotations

from datetime import datetime
import json
import re
import tempfile
from pathlib import Path

from . import __version__
from .backends import experiment_python, probe_backends
from .evidence import read_object
from .falsify_bundle import FileSnapshot, capture_inputs, digest, locate_log, save_bundles, stage_verified
from .falsify_float import _check_float_soundness
from .proc import default_falsify_memory_mb, run

MARK = "QED_FALSIFY_RESULT "

QUICK_TEMPLATE = '''\
import itertools, math, fractions, random
from math import *
from fractions import Fraction
from itertools import combinations, permutations, product
from qed_falsify import forall
{seeding}{setup}
forall({domains!r}, {claim!r}, where={where!r}, max_counterexamples={maxc}, env=globals())
'''


def _execute(python, script, cwd, argv, seed, timeout):
    env = {"PYTHONPATH": str(Path(__file__).resolve().parent / "pylib"), "PYTHONDONTWRITEBYTECODE": "1",
           "QED_FALSIFY_SEED": str(seed) if seed is not None else None}
    r = run([python, str(script), *argv], cwd=cwd, timeout=timeout,
            env=env, max_rss_mb=default_falsify_memory_mb())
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
    return {
        "verdict": verdict, "scope": data.get("scope"), "seed": data.get("seed"),
        "metadata": data.get("metadata"), "checked": data.get("checked"), "skipped": data.get("skipped"),
        "counterexamples": clean_cxs, "undefined": undefs, "errors": errs, "exhausted": data.get("exhausted"),
        "exhaustive": bool(r.ok and data.get("exhausted") and verdict in ("counterexample_found", "no_counterexample")),
        "stdout": "\n".join(plain)[-4000:], "stderr": r.err[-3000:] if verdict in ("error", "timeout") else "",
        "seconds": round(r.seconds, 2),
        "note": "No counterexample in the tested range is evidence, not a proof."
                if verdict == "no_counterexample" else "",
    }


def _quick_script(args):
    if not args.claim or not args.forall:
        raise ValueError("give a script, or --forall VAR=ITERABLE together with --claim EXPR")
    if args.script_arg:
        raise ValueError("--script-arg requires a script")
    domains = []
    for spec in args.forall:
        if "=" not in spec:
            raise ValueError(f"--forall expects VAR=ITERABLE, got {spec!r}")
        var, it = spec.split("=", 1)
        domains.append((var.strip(), it.strip()))
    seeding = f"random.seed({args.seed})\n" if args.seed is not None else ""
    return QUICK_TEMPLATE.format(seeding=seeding, setup=args.setup_code or "", domains=domains,
                                 claim=args.claim, where=args.where, maxc=args.max_counterexamples).encode()


def _experiment(args):
    mode = "script" if args.script else "quick"
    script = Path(args.script) if args.script else None
    cwd = script.resolve().parent if script else Path.cwd()
    inputs = capture_inputs(args.input, cwd)
    python = experiment_python()
    environment = probe_backends(python, include_tool_versions=False)
    with tempfile.TemporaryDirectory(prefix="qed-falsify-") as tmp:
        if script is None:
            script = Path(tmp) / "script.py"
            script.write_bytes(_quick_script(args))
        elif not script.is_file():
            raise ValueError(f"no such script: {args.script}")
        script_snapshot = FileSnapshot.capture(script)
        source = script_snapshot.data
        script_hash = digest(source)
        report = _execute(python, script.resolve(), cwd, args.script_arg, args.seed, args.timeout)
        if args.script:
            warnings = _check_float_soundness(source)
        else:
            warnings = _check_float_soundness("from math import *\n" + (args.setup_code or ""),
                                              claims=(args.claim, args.where),
                                              domain_names=[spec.partition("=")[0].strip() for spec in args.forall])
        if script_snapshot.changed():
            warnings.append({"code": "script_modified_during_run",
                             "message": "The script changed during execution. The snapshot holds its initial bytes."})

    for info, snapshot in inputs:
        if snapshot.changed():
            warnings.append({"code": "input_modified_during_run", "input": info["name"],
                             "message": f"Input {info['name']} changed during execution. "
                                        "The snapshot holds its initial bytes."})

    if report["seed"] is not None and type(report["seed"]) is not int:
        warnings.append({"code": "invalid_reported_seed",
                         "message": "The script reported an invalid seed. Using the command-line seed if provided."})
        report["seed"] = None
    seed = args.seed if report["seed"] is None else report["seed"]
    scope = args.scope if report["scope"] is None else report["scope"]
    exhaustive = report.pop("exhaustive")
    report.update(schema_version=2, label=args.label, mode=mode, script=args.script,
                  claim=args.claim if mode == "quick" else None, domains=args.forall if mode == "quick" else None,
                  where=args.where if mode == "quick" else None, seed=seed, scope=scope, warnings=warnings)
    if report["metadata"] is None:
        report["metadata"] = {}
    report["reproducibility"] = dict(environment, script_sha256=script_hash, bundle_dir=None,
                                     snapshot_script=None, inputs=[info for info, _ in inputs],
                                     script_args=args.script_arg, seed=seed, scope=scope, exhaustive=exhaustive,
                                     created_at=datetime.now().astimezone().isoformat(), qed_version=__version__)
    return save_bundles(report, source, inputs, args.bundle_dir)


def _error(message, as_json):
    if as_json:
        print(json.dumps({"ok": False, "status": "error", "error": str(message)}))
    else:
        print(f"qed falsify: {message}")
    return 2


def rerun_falsify(log_ref: str, *, timeout: int | None = None, as_json: bool = False) -> int:
    try:
        log = locate_log(log_ref)
        original = read_object(log)
        repro = original.get("reproducibility")
        if (original.get("schema_version") != 2 or not isinstance(repro, dict)
                or not repro.get("snapshot_script")):
            raise ValueError("log has no frozen snapshot (legacy v1 or unlogged run)")
        argv = repro.get("script_args")
        if not isinstance(argv, list) or not all(isinstance(arg, str) and "\0" not in arg for arg in argv):
            raise ValueError("invalid script arguments")
        if "seed" not in repro or (repro["seed"] is not None and type(repro["seed"]) is not int):
            raise ValueError("invalid experiment seed")
    except (OSError, ValueError) as exc:
        return _error(exc, as_json)

    with tempfile.TemporaryDirectory(prefix="qed-rerun-") as tmp:
        directory = Path(tmp).resolve()
        try:
            stage_verified(log, repro, directory)
        except (OSError, ValueError, RuntimeError, KeyError, TypeError) as exc:
            result = dict(ok=False, status="tampered", matched=False, integrity_ok=False,
                          integrity_errors=[str(exc)], original_log=str(log))
            print(json.dumps(result, indent=2) if as_json else f"falsify: tampered ({exc})")
            return 1
        python = experiment_python()
        env = dict(probe_backends(python, include_tool_versions=False), qed_version=__version__)
        replay = _execute(python, directory / "script.py", directory, argv, repro["seed"],
                          120 if timeout is None else timeout)

    fields = ("verdict", "checked", "skipped", "exhausted", "counterexamples", "undefined")
    expected = {key: original.get(key) for key in fields}
    actual = {key: replay[key] for key in fields}
    mismatches = _differences(expected, actual)
    env_diffs = _differences({key: repro.get(key) for key in env}, env)
    matched = not mismatches
    status = "reproduced" if matched else "mismatch"
    result = dict(ok=matched, status=status, matched=matched, original_log=str(log),
                  script_sha256=repro["script_sha256"], integrity_ok=True, original=expected,
                  rerun=dict(actual, seconds=replay["seconds"]), mismatches=mismatches, environment_diffs=env_diffs)
    if as_json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print(f"falsify: {status}")
        for diff in mismatches + env_diffs:
            print(f"  {diff['field']}: expected {diff['expected']!r}, got {diff['actual']!r}")
    return 0 if matched else 1


def _json_equal(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(_json_equal(value, b[key]) for key, value in a.items())
    if isinstance(a, list):
        return len(a) == len(b) and all(_json_equal(x, y) for x, y in zip(a, b))
    return a == b


def _differences(expected, actual):
    return [{"field": key, "expected": value, "actual": actual[key]}
            for key, value in expected.items() if not _json_equal(value, actual[key])]


def cmd_falsify(args) -> int:
    if args.backends or args.rerun is not None:
        if (args.script is not None or args.claim is not None or args.forall
                or (args.backends and args.rerun is not None)):
            return _error("--backends and --rerun each require a separate invocation", args.json)
        if args.backends:
            info = probe_backends(include_tool_versions=True)
            if args.json:
                print(json.dumps(dict(ok=True, **info), indent=2))
            else:
                for name, version in {"python": info["python_version"], **info["packages"], **info["tools"]}.items():
                    print(f"{name:14} {version or 'unavailable'}")
            return 0
        return rerun_falsify(args.rerun, timeout=args.timeout, as_json=args.json)

    try:
        report = _experiment(args)
    except (ValueError, OSError) as exc:
        return _error(exc, args.json)
    verdict = report["verdict"]
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(f"falsify: {verdict.upper()}  ({report['seconds']}s"
              + (f", {report['checked']} cases checked" if report["checked"] is not None else "") + ")")
        for label, entries in (("counterexample", report["counterexamples"]), ("undefined", report["undefined"]),
                               ("error", report["errors"])):
            for entry in entries:
                print(f"  {label}: {entry}")
        if report["stdout"].strip():
            print(report["stdout"].rstrip())
        if report["stderr"].strip():
            print(report["stderr"].rstrip())
        for warning in report["warnings"]:
            print("  warning: " + warning["message"])
        if report["note"]:
            print("  note: " + report["note"])
    return {"counterexample_found": 1, "no_counterexample": 0}.get(verdict, 2)
