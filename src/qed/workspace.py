"""`qed init` and `qed ledger`: the disk-backed research workspace.

Layout of .math-research/:

  problem.md                 the problem statement and the locked formal target
  briefings/                 per-prover briefings written by summarizers
  attempts/                  UNVERIFIED drafts (natural-language proofs, Lean sketches)
  verdicts/                  verifier reports on attempts
  falsify/                   logs of counterexample searches
  record.md                  what was tried and why it failed
  verified_ledger.md         ONLY machine-verified lemmas (written by `qed ledger add`)
  standing_instructions.md   process-level guidance updated between rounds
  lean/                      Lake project (shares Mathlib with the QED base project)
  paper/                     manuscript sources and the built PDF
"""

from __future__ import annotations

import json
import os
import re
import shutil
import time
from pathlib import Path

from . import paths
from .audit import audit_project, write_reports, render_text
from .proc import file_lock, lean_memory_mb

LEDGER = "verified_ledger.md"
LEDGER_JSON = "verified_ledger.json"


def link_shared_packages(lean_dir: Path) -> str:
    """Reuse the base project's Mathlib checkout and build cache instead of a multi-GB copy."""
    base = paths.lean_base()
    src_pkgs = base / ".lake" / "packages"
    if not src_pkgs.is_dir():
        return "base project missing: run `qed setup`, then `lake update` inside " + str(lean_dir)
    for name in ("lake-manifest.json", "lean-toolchain"):
        if (base / name).exists():
            shutil.copy(base / name, lean_dir / name)
    (lean_dir / ".lake").mkdir(exist_ok=True)
    dst = lean_dir / ".lake" / "packages"
    if dst.is_symlink() or dst.exists():
        return "packages already present"
    os.symlink(src_pkgs, dst, target_is_directory=True)
    return f"linked {dst} -> {src_pkgs}"


def cmd_link(args) -> int:
    """Make a checked-out Lake project (an example, a colleague's workspace) buildable without a second Mathlib."""
    project = Path(args.project).resolve()
    if not (project / "lakefile.toml").exists() and not (project / "lakefile.lean").exists():
        print(f"qed link: {project} is not a Lake project")
        return 2
    base_tc = (paths.lean_base() / "lean-toolchain")
    if base_tc.exists() and (project / "lean-toolchain").exists() and \
            base_tc.read_text().strip() != (project / "lean-toolchain").read_text().strip():
        print(f"qed link: toolchain mismatch (project: {(project / 'lean-toolchain').read_text().strip()}, "
              f"QED base: {base_tc.read_text().strip()}); build it standalone with `lake exe cache get && lake build`")
        return 1
    print(link_shared_packages(project))
    return 0


def cmd_init(args) -> int:
    root = Path(args.dir).resolve()
    ws = root / paths.WORKSPACE_DIRNAME
    if ws.exists():
        print(f"qed init: {ws} already exists; refusing to overwrite a workspace")
        return 2
    problem = args.problem or ""
    if args.problem_file:
        problem = Path(args.problem_file).read_text()
    if not problem.strip():
        problem = "_State the problem here, exactly as given. Do not add hints._"
    shutil.copytree(paths.TEMPLATES / "workspace", ws)
    for keep in ws.rglob(".gitkeep"):
        keep.unlink()
    (ws / "problem.md").write_text((ws / "problem.md").read_text().replace("{{PROBLEM}}", problem.strip()))
    for d in ("falsify", "paper"):
        (ws / d).mkdir(exist_ok=True)
    lean_dir = ws / "lean"
    shutil.copytree(paths.TEMPLATES / "lean-project", lean_dir)
    mem = lean_memory_mb()
    lf = lean_dir / "lakefile.toml"
    if lf.exists() and mem:
        lf.write_text(lf.read_text().replace('"-M6144"', f'"-M{mem}"'))
    msg = link_shared_packages(lean_dir)
    out = {"ok": True, "workspace": str(ws), "lean_project": str(lean_dir), "packages": msg}
    if args.json:
        print(json.dumps(out, indent=2))
    else:
        print(f"created {ws}\n  lean project: {lean_dir}\n  mathlib: {msg}")
        print("next: formalize the target statement in lean/Research/, then `qed lock -t <Theorem>`")
    return 0


def _workspace(args) -> Path | None:
    return Path(args.workspace).resolve() if getattr(args, "workspace", None) else paths.find_workspace()


def load_ledger(ws: Path) -> dict:
    f = ws / LEDGER_JSON
    return json.loads(f.read_text()) if f.exists() else {"version": 1, "entries": []}


def cmd_ledger(args) -> int:
    ws = _workspace(args)
    if not ws:
        print("qed ledger: no .math-research workspace found (run `qed init`)")
        return 2
    if args.action == "list":
        return _ledger(args, ws)
    with file_lock(ws / ".ledger.lock"):  # read-modify-write of the ledger must not interleave
        return _ledger(args, ws)


def _ledger(args, ws: Path) -> int:
    project = ws / "lean"
    ledger = load_ledger(ws)
    if args.action == "list":
        print(json.dumps(ledger, indent=2, ensure_ascii=False) if args.json else
              "\n".join(f"{e['theorem']}  ({e['module']})\n    {' '.join(e['statement'].split())}" for e in ledger["entries"]) or "(ledger is empty)")
        return 0
    if args.action == "exclude":
        # A dead end enters the ledger only with a reproducible counterexample on file.
        ev = None
        if args.evidence:
            cand = Path(args.evidence)
            if cand.exists():
                ev = cand.resolve()
            elif not cand.is_absolute() and (ws / cand).exists():
                ev = (ws / cand).resolve()
        if not args.claim or not ev or not ev.exists():
            print("qed ledger exclude: need --claim TEXT and --evidence <falsify log .json>")
            return 2
        log = json.loads(ev.read_text())
        if log.get("verdict") != "counterexample_found" or not log.get("counterexamples"):
            print(f"REFUSED: {ev.name} does not contain a counterexample (verdict: {log.get('verdict')})")
            return 1
        try:
            rel = str(ev.relative_to(ws))
        except ValueError:
            rel = str(ev)
        entry = {"claim": args.claim, "evidence": rel, "counterexample": log["counterexamples"][0],
                 "excluded_at": time.strftime("%Y-%m-%dT%H:%M:%S%z")}
        ledger.setdefault("excluded", [])
        ledger["excluded"] = [e for e in ledger["excluded"] if e["evidence"] != rel] + [entry]
        _write_ledger(ws, ledger)
        print(json.dumps({"ok": True, "excluded": entry}, indent=2, ensure_ascii=False) if args.json else
              f"ledger: excluded \"{args.claim}\" ({rel})")
        return 0
    if args.action == "add":
        if not args.theorem:
            print("qed ledger add: give at least one --theorem NAME")
            return 2
        # Lemmas have no locked statement; everything else is enforced. Other unfinished
        # declarations in the project do not block a lemma that does not depend on them.
        report = audit_project(project, args.theorem, use_lock=False, targets_only=True)
        if not report["ok"]:
            print(json.dumps(report, indent=2, ensure_ascii=False) if args.json else
                  "REFUSED: the lemma did not pass the audit, so it stays out of the ledger.\n" + render_text(report))
            return 1
        known = {e["theorem"]: e for e in ledger["entries"]}
        added = []
        for t in report["targets"]:
            entry = {"theorem": t["name"], "module": t["module"], "statement": t["statement"],
                     "fingerprint": t["fingerprint"], "axioms": t["axioms"], "note": args.note,
                     "raw_print_axioms": t["raw_print_axioms"], "verified_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                     "lean_toolchain": report.get("lean_toolchain"), "mathlib": report.get("mathlib")}
            if t["name"] in known:
                ledger["entries"] = [entry if e["theorem"] == t["name"] else e for e in ledger["entries"]]
            else:
                ledger["entries"].append(entry)
            added.append(entry)
        _write_ledger(ws, ledger)
        print(json.dumps({"ok": True, "added": added}, indent=2, ensure_ascii=False) if args.json else
              "\n".join(f"ledger += {e['theorem']}  [{', '.join(e['axioms']) or 'no axioms'}]" for e in added))
        return 0
    # verify: re-audit every entry and compare fingerprints
    names = [e["theorem"] for e in ledger["entries"]]
    if not names:
        print("(ledger is empty)")
        return 0
    report = audit_project(project, names, use_lock=False, targets_only=True)
    now = {t["name"]: t for t in report["targets"]}
    drift = [e["theorem"] for e in ledger["entries"]
             if not now.get(e["theorem"], {}).get("exists") or now[e["theorem"]]["fingerprint"] != e["fingerprint"]]
    ok = report["ok"] and not drift
    write_reports(report, ws / "verdicts" / "ledger-audit")
    if args.json:
        print(json.dumps({"ok": ok, "changed_statements": drift, "audit": report}, indent=2, ensure_ascii=False))
    else:
        print(render_text(report))
        if drift:
            print("LEDGER DRIFT: statement changed or missing since it was verified: " + ", ".join(drift))
        print("ledger verified" if ok else "LEDGER NOT VERIFIED")
    return 0 if ok else 1


def _write_ledger(ws: Path, ledger: dict) -> None:
    (ws / LEDGER_JSON).write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + "\n")
    md = ws / LEDGER
    text = md.read_text() if md.exists() else "# Verified ledger\n\n"
    head = re.split(r"^## Excluded", text, flags=re.M)[0]
    body = ["## Excluded (dead ends established by a counterexample)", ""]
    for x in ledger.get("excluded", []):
        body.append(f"- **False:** {x['claim']} — counterexample `{json.dumps(x['counterexample'], ensure_ascii=False)}` (`{x['evidence']}`)")
    body += ["", "## Verified lemmas", ""]
    for e in ledger["entries"]:
        body += [f"### `{e['theorem']}`", ""]
        if e.get("note"):
            body += [e["note"], ""]
        body += [f"- Import: `import {e['module']}`", f"- Axioms: {', '.join(e['axioms']) or 'none'}",
                 f"- Fingerprint: `{e['fingerprint']}`", f"- Verified: {e['verified_at']}", "",
                 "```lean", e["statement"], "```", ""]
    md.write_text(head + "\n".join(body))
