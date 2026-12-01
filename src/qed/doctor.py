"""`qed doctor`: end-to-end health check with actionable remedies."""

from __future__ import annotations

import json
import os
import shlex
import shutil
import tempfile
from pathlib import Path

from . import __version__, paths
from .harnesses import HARNESSES, active_skills_dirs, detect_harnesses
from .runtime import read_manifest, runtime_mode, tree_hash, working_qed
from .setup_cmd import bundled_skills
from .audit import project_modules, uncached_imports
from .proc import (default_build_jobs, default_rss_budget_mb, file_lock, lean_memory_mb, run,
                   single_lean_rss_budget_mb, total_ram_gb, which)


def _check(checks: list, cid: str, ok: bool, detail: str, fix: str = "", required: bool = True) -> bool:
    checks.append({"id": cid, "ok": bool(ok), "required": required, "detail": detail,
                   **({"fix": fix} if (fix and not ok) else {})})
    return ok


def _check_mathlib_build(checks: list, base: Path, setup_cmd_hint: str) -> None:
    mods = project_modules(base)
    missing = uncached_imports(base, mods)
    if missing:
        missing_mods = sorted({d["module"] for d in missing})
        if missing_mods == ["(dependencies)"]:
            detail = "project dependencies are missing (.lake/packages); refusing source build"
            fix = setup_cmd_hint
        else:
            detail = f"missing precompiled Mathlib cache for: {', '.join(missing_mods)} (refusing source build)"
            fix = f"qed cache get {' '.join(missing_mods)}"
        _check(checks, "lean:mathlib_build", False, detail, fix)
        return

    shutil.rmtree(base / ".lake" / "build", ignore_errors=True)
    rss_cap = default_rss_budget_mb()
    b = run(["lake", "build", "Research"], cwd=base, timeout=1800, max_rss_mb=rss_cap)
    tail = (b.text.strip().splitlines() or ["ok"])[-1]
    _check(checks, "lean:mathlib_build", b.ok, f"smoke theorem built in {b.seconds:.1f}s" if b.ok else tail,
           "qed cache get Mathlib.Tactic")
    if b.ok:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
            f.write("import Research.Basic\n#print axioms Research.doctor_smoke\n")
        mem = lean_memory_mb()
        a = run(["lake", "env", "lean", *(["-M", str(mem)] if mem else []), f.name],
                cwd=base, timeout=600, max_rss_mb=single_lean_rss_budget_mb())
        Path(f.name).unlink(missing_ok=True)
        _check(checks, "lean:axiom_audit", a.ok and "sorryAx" not in a.out and "depends on axioms" in a.out,
               " ".join(a.out.split())[:200] or a.text[-200:], setup_cmd_hint)


def collect(quick: bool = False, deferred: set[str] | None = None) -> dict:
    deferred = set(deferred or ())
    quick = quick or "lean" in deferred
    fallback = paths.tools_bin() / "qed"
    candidate = paths.user_which("qed", persistent=True)
    on_path = working_qed(candidate)
    if on_path:
        setup_cmd_hint = "qed setup --yes"
    elif fallback.exists():
        setup_cmd_hint = f"{shlex.quote(str(fallback))} setup --yes"
    else:
        setup_cmd_hint = "npx -y qed-agents@latest setup --yes"

    checks: list = []
    for tool in ("git", "curl"):
        _check(checks, f"tool:{tool}", bool(which(tool)), which(tool) or "not found", f"install {tool}")

    lake = which("lake")
    _check(checks, "lean:elan", bool(which("elan")), which("elan") or "not found", setup_cmd_hint)
    base = paths.lean_base()
    base_ok = _check(checks, "lean:project", (base / "lakefile.toml").exists(), str(base), setup_cmd_hint)
    if "lean" in deferred:
        _check(checks, "lean:toolchain", False, "deferred (skipped by you)", required=False)
        ml = base / ".lake/packages/mathlib"
        _check(checks, "lean:mathlib", ml.is_dir(), str(ml), required=False)
    elif lake and base_ok:
        v = run(["lake", "env", "lean", "--version"], cwd=base, timeout=300)
        _check(checks, "lean:toolchain", v.ok, v.out.strip().splitlines()[0] if v.ok else v.text.strip()[-300:], setup_cmd_hint)
        ml = base / ".lake" / "packages" / "mathlib"
        man = {}
        try:
            man = {p["name"]: p for p in json.loads((base / "lake-manifest.json").read_text())["packages"]}
        except Exception:
            pass
        rev = man.get("mathlib", {}).get("inputRev") or man.get("mathlib", {}).get("rev", "?")
        _check(checks, "lean:mathlib", ml.is_dir(), f"mathlib @ {rev}" if ml.is_dir() else "not cloned", setup_cmd_hint)
        if not quick and ml.is_dir():
            with file_lock(base / ".lake" / "qed-audit.lock"):
                _check_mathlib_build(checks, base, setup_cmd_hint)
    else:
        _check(checks, "lean:toolchain", False, "lake not found", setup_cmd_hint)

    py = paths.venv_python()
    if py.exists():
        r = run([py, "-c", "import sympy, numpy; print('sympy', sympy.__version__, 'numpy', numpy.__version__)"])
        _check(checks, "python:falsify_env", r.ok, r.out.strip() or r.text.strip()[-200:], setup_cmd_hint)
    else:
        _check(checks, "python:falsify_env", False, f"{py} missing", setup_cmd_hint)

    if which("tectonic"):
        tex_ok, tex_detail = True, f"tectonic: {which('tectonic')}"
    elif which("latexmk") and which("xelatex"):
        tex_ok, tex_detail = True, f"latexmk + xelatex: {which('latexmk')}, {which('xelatex')}"
    else:
        tex_ok, tex_detail = False, "no Unicode LaTeX engine found (need tectonic, or latexmk + xelatex)"
    _check(checks, "latex:engine", tex_ok, tex_detail, setup_cmd_hint)

    for check in checks:
        if check["id"].partition(":")[0] in deferred:
            check["required"] = False
            if not check["ok"]:
                check["detail"] = "deferred (skipped by you)"
                check.pop("fix", None)

    manifest = read_manifest()
    records = manifest.get("skills", {})
    owned_harnesses = {record["harness"] for record in records.values()}
    bundled = bundled_skills()
    repair = f"{setup_cmd_hint} --skip lean,python,latex"
    cli_repair = f"{setup_cmd_hint} --skip agents,lean,python,latex" if manifest.get("skills_managed_externally") else repair
    for name in detect_harnesses():
        harness = HARNESSES[name]
        if manifest.get("skills_managed_externally") and name not in owned_harnesses:
            _check(checks, f"agent:{name}", True, f"{harness.label}: skills managed externally", required=False)
            continue
        drift = []
        for root in active_skills_dirs(harness):
            for skill, expected in bundled.items():
                dest = root / skill
                if not (dest / "SKILL.md").is_file():
                    drift.append(f"missing {dest}")
                    continue
                actual = tree_hash(dest)
                if actual != expected:
                    saved = records.get(str(dest), {}).get("hash")
                    drift.append(f"{'outdated' if actual == saved else 'modified'} {dest}")
        _check(checks, f"agent:{name}", not drift, f"{harness.label}: " + (", ".join(drift) or "skills installed"),
               repair, required=False)
    detail = candidate or "qed not on PATH"
    if candidate and not on_path:
        detail = f"{candidate} (not QED)"
    _check(checks, "cli:on_path", on_path, detail, cli_repair, required=False)
    link = paths.bin_dir() / "qed"
    if link.is_symlink() and not link.exists():
        _check(checks, "cli:link", False, f"dangling symlink -> {os.readlink(link)}", cli_repair, required=False)
    _check(checks, "cli:runtime", True, f"{runtime_mode()} (qed {__version__})", required=False)
    ram = total_ram_gb()
    ram_s = f"{ram:.0f} GiB host" if ram else "unknown RAM"
    _check(checks, "guard:memory", True,
           f"{ram_s}: lean -M {lean_memory_mb() or 'off'} MiB, jobs={default_build_jobs()}, rss_cap={default_rss_budget_mb() or 'off'} MiB",
           required=False)

    ok = all(c["ok"] for c in checks if c["required"])
    return {"ok": ok, "home": str(paths.qed_home()), "checks": checks}


def cmd_doctor(args) -> int:
    report = collect(quick=getattr(args, "quick", False))
    return show_report(report, getattr(args, "json", False))


def show_report(report: dict, as_json: bool = False) -> int:
    if as_json:
        print(json.dumps(report, indent=2))
    else:
        print("QED doctor")
        for c in report["checks"]:
            mark = "✓" if c["ok"] else ("✗" if c["required"] else "!")
            print(f"  {mark} {c['id']:<22} {c['detail']}")
            if "fix" in c:
                print(f"      fix: {c['fix']}")
        print("All required checks passed." if report["ok"] else "Some required checks FAILED.")
    return 0 if report["ok"] else 1
