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
from contextlib import ExitStack
from pathlib import Path

from . import paths
from .audit import audit_project, fingerprint_matches, render_text, write_reports
from .evidence import Refused, counterexample, evidence_path, portable_path, read_evidence, read_object
from .proc import file_lock, lean_memory_mb
from .runtime import atomic_write

LEDGER = "verified_ledger.md"
LEDGER_JSON = "verified_ledger.json"


def _manifest_packages(path: Path) -> dict:
    manifest = json.loads(path.read_text())
    if not isinstance(manifest, dict) or not isinstance(manifest.get("packages"), list):
        raise ValueError("expected a packages list")
    packages = {}
    for package in manifest["packages"]:
        name = package.get("name") if isinstance(package, dict) else None
        if not isinstance(name, str) or not name or name in packages:
            raise ValueError(f"invalid or duplicate package name {name!r}")
        packages[name] = package
    return packages


def link_shared_packages(lean_dir: Path) -> tuple[bool, str]:
    """Reuse the base project's Mathlib checkout and build cache instead of a multi-GB copy."""
    base = paths.lean_base().absolute()
    src_pkgs = base / ".lake" / "packages"
    if not src_pkgs.is_dir():
        return False, f"missing shared packages at {src_pkgs}. Run `qed setup` first, then retry `qed link`."
    standalone = "Build standalone with `lake exe cache get && lake build`."
    base_tc, project_tc = base / "lean-toolchain", lean_dir / "lean-toolchain"
    base_manifest, project_manifest = base / "lake-manifest.json", lean_dir / "lake-manifest.json"
    dst = lean_dir / ".lake" / "packages"
    try:
        for path in (base_tc, project_tc, base_manifest, project_manifest):
            if (path.exists() or path.is_symlink()) and not path.is_file():
                return False, f"expected a file at {path}. {standalone}"
        if base_tc.exists() and project_tc.exists():
            shared, local = base_tc.read_text().strip(), project_tc.read_text().strip()
            if shared != local:
                return False, f"toolchain mismatch (project: {local}, QED base: {shared}). {standalone}"
        if project_manifest.exists():
            try:
                local_packages = _manifest_packages(project_manifest)
                shared_packages = _manifest_packages(base_manifest)
            except (ValueError, OSError) as e:
                return False, f"cannot compare lake-manifest.json files: {e}. {standalone}"
            mismatched = []
            for name, local_pkg in local_packages.items():
                shared_pkg = shared_packages.get(name, {})
                if (not local_pkg.get("rev") or local_pkg["rev"] != shared_pkg.get("rev")
                        or ("type" in local_pkg and "type" in shared_pkg and local_pkg["type"] != shared_pkg["type"])):
                    mismatched.append(name)
            if mismatched:
                return False, f"manifest mismatch for {', '.join(mismatched)}. {standalone}"

        already_linked = dst.is_symlink()
        if already_linked:
            if not dst.exists() or dst.resolve() != src_pkgs.resolve():
                return False, f"{dst} already points to {os.readlink(dst)}"
        elif dst.exists():
            return False, f"{dst} already exists locally. Refusing to replace it or overwrite lake-manifest.json."
        elif (dst.parent.exists() or dst.parent.is_symlink()) and not dst.parent.is_dir():
            return False, f"expected a directory at {dst.parent}"

        for src, dest in ((base_manifest, project_manifest), (base_tc, project_tc)):
            if src.is_file() and not dest.exists():
                with src.open("rb") as source, dest.open("xb") as target:
                    shutil.copyfileobj(source, target)
        if already_linked:
            return True, f"already linked {dst} -> {src_pkgs}"
        dst.parent.mkdir(exist_ok=True)
        os.symlink(src_pkgs, dst, target_is_directory=True)
    except (OSError, UnicodeError) as e:
        return False, f"cannot link shared packages: {e}"
    return True, f"linked {dst} -> {src_pkgs}"


def cmd_link(args) -> int:
    """Make a checked-out Lake project (an example, a colleague's workspace) buildable without a second Mathlib."""
    project = Path(args.project).resolve()
    if not (project / "lakefile.toml").exists() and not (project / "lakefile.lean").exists():
        print(f"qed link: {project} is not a Lake project")
        return 2
    ok, msg = link_shared_packages(project)
    print(msg)
    return 0 if ok else 1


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
    ok, msg = link_shared_packages(lean_dir)
    out = {"ok": True, "workspace": str(ws), "lean_project": str(lean_dir), "packages": msg, "packages_linked": ok}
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
    return read_object(f) if f.exists() else {"version": 1, "entries": []}


def cmd_ledger(args) -> int:
    ws = _workspace(args)
    if not ws:
        print("qed ledger: no .math-research workspace found (run `qed init`)")
        return 2
    if args.action == "exclude":
        if not args.claim or not args.evidence:
            print("qed ledger exclude: need --claim TEXT and --evidence <falsify log .json>")
            return 2
        try:
            path = evidence_path(ws, args.evidence)
            if not path.is_file():
                print(f"qed ledger exclude: missing evidence {path}")
                return 2
            entry = exclude_claim_in_ledger(ws, args.claim, path)
        except Refused as exc:
            print(f"REFUSED: {exc}")
            return 1
        except (OSError, ValueError, KeyError, TypeError) as exc:
            print(f"qed ledger exclude: {exc}")
            return 2
        print(json.dumps({"ok": True, "excluded": entry}, indent=2, ensure_ascii=False) if args.json else
              f"ledger: excluded \"{args.claim}\" ({entry['evidence']})")
        return 0
    if args.action == "list":
        return _ledger(args, ws)
    with file_lock(ws / ".ledger.lock"):  # read-modify-write of the ledger must not interleave
        return _ledger(args, ws)


def exclude_claim_in_ledger(ws: Path, claim: str, evidence_path: Path, *, log=None, records=None) -> dict:
    """Publish the exclusion and optional conjecture records under the ledger lock.

    The conjecture caller already holds .conjectures.lock and supplies the exact log
    it validated, so both records describe the same witness even if the file moves.
    """
    with file_lock(ws / ".ledger.lock"):
        witness = counterexample(evidence_path, read_evidence(evidence_path) if log is None else log)
        rel = portable_path(ws, evidence_path)
        ledger = load_ledger(ws)
        excluded = {}
        for previous in ledger.get("excluded", []):
            if not isinstance(previous, dict):
                raise ValueError(f"{LEDGER_JSON}: expected an excluded claim object")
            excluded[(previous.get("claim"), previous.get("evidence"))] = previous
        key = (claim, rel)
        entry = excluded.get(key)
        if entry is None:
            entry = {"claim": claim, "evidence": rel, "excluded_at": time.strftime("%Y-%m-%dT%H:%M:%S%z")}
            excluded[key] = entry
        entry["counterexample"] = witness
        ledger["excluded"] = list(excluded.values())
        _write_ledger(ws, ledger, records)
        return entry


def _ledger(args, ws: Path) -> int:
    project = ws / "lean"
    try:
        ledger = load_ledger(ws)
    except (OSError, ValueError) as exc:
        print(f"qed ledger: {exc}")
        return 2
    if args.action == "list":
        print(json.dumps(ledger, indent=2, ensure_ascii=False) if args.json else
              "\n".join(f"{e['theorem']}  ({e['module']})\n    {' '.join(e['statement'].split())}" for e in ledger["entries"]) or "(ledger is empty)")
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
                  f"REFUSED: audit verdict {report['verdict']}.\n" + render_text(report))
            return 1
        known = {e["theorem"]: e for e in ledger["entries"]}
        added = []
        for t in report["targets"]:
            entry = {"theorem": t["name"], "module": t["module"], "statement": t["statement"],
                     "fingerprint": t["fingerprint"], "fingerprint_version": t["fingerprint_version"],
                     "axioms": t["axioms"], "note": args.note,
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
             if not now.get(e["theorem"], {}).get("exists") or not fingerprint_matches(e, now[e["theorem"]])]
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


def write_records(records: dict) -> None:
    """Publish each file atomically. Restore earlier files if a later write fails.

    The caller holds the workspace lock(s) for every record in the batch.
    """
    with ExitStack() as rollback:
        for path, content in records.items():
            original = None
            if path.exists():
                with path.open(newline="") as previous:
                    original = previous.read()
            atomic_write(path, content)
            if original is None:
                rollback.callback(path.unlink, missing_ok=True)
            else:
                rollback.callback(atomic_write, path, original)
        rollback.pop_all()


def _write_ledger(ws: Path, ledger: dict, records=None) -> None:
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
    # A stopped writer may leave the ledger pending, but an exclusion must
    # never become visible before the conjecture's refuted status.
    files = dict(records or {})
    files[ws / LEDGER_JSON] = json.dumps(ledger, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    files[md] = head + "\n".join(body)
    write_records(files)
