"""`qed doctor`: end-to-end health check with actionable remedies."""

from __future__ import annotations

import json
import shutil
import tempfile
from pathlib import Path

from . import paths
from .audit import project_modules, uncached_imports
from .proc import (default_build_jobs, default_rss_budget_mb, file_lock, lean_memory_mb, run,
                   single_lean_rss_budget_mb, total_ram_gb, which)


def _check(checks: list, cid: str, ok: bool, detail: str, fix: str = "", required: bool = True) -> bool:
    checks.append({"id": cid, "ok": bool(ok), "required": required, "detail": detail,
                   **({"fix": fix} if (fix and not ok) else {})})
    return ok


def _check_mathlib_build(checks: list, base: Path) -> None:
    mods = project_modules(base)
    missing = uncached_imports(base, mods)
    if missing:
        missing_mods = sorted({d["module"] for d in missing})
        if missing_mods == ["(dependencies)"]:
            detail = "project dependencies are missing (.lake/packages); refusing source build"
            fix = "qed setup"
        else:
            detail = f"missing precompiled Mathlib cache for: {', '.join(missing_mods)} (refusing source build)"
            fix = f"cd {base} && lake exe cache get {' '.join(missing_mods)}"
        _check(checks, "lean:mathlib_build", False, detail, fix)
        return

    shutil.rmtree(base / ".lake" / "build", ignore_errors=True)
    rss_cap = default_rss_budget_mb()
    b = run(["lake", "build", "Research"], cwd=base, timeout=1800, max_rss_mb=rss_cap)
    tail = (b.text.strip().splitlines() or ["ok"])[-1]
    _check(checks, "lean:mathlib_build", b.ok, f"smoke theorem built in {b.seconds:.1f}s" if b.ok else tail,
           "cd " + str(base) + " && lake exe cache get && lake build")
    if b.ok:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
            f.write("import Research.Basic\n#print axioms Research.doctor_smoke\n")
        mem = lean_memory_mb()
        a = run(["lake", "env", "lean", *(["-M", str(mem)] if mem else []), f.name],
                cwd=base, timeout=600, max_rss_mb=single_lean_rss_budget_mb())
        Path(f.name).unlink(missing_ok=True)
        _check(checks, "lean:axiom_audit", a.ok and "sorryAx" not in a.out and "depends on axioms" in a.out,
               " ".join(a.out.split())[:200] or a.text[-200:], "qed setup")


def collect(quick: bool = False) -> dict:
    from .setup_cmd import detect_agents, AGENTS

    checks: list = []
    for tool in ("git", "curl"):
        _check(checks, f"tool:{tool}", bool(which(tool)), which(tool) or "not found", f"install {tool}")

    lake = which("lake")
    _check(checks, "lean:elan", bool(which("elan")), which("elan") or "not found", "qed setup")
    base = paths.lean_base()
    base_ok = _check(checks, "lean:project", (base / "lakefile.toml").exists(), str(base), "qed setup")
    if lake and base_ok:
        v = run(["lake", "env", "lean", "--version"], cwd=base, timeout=300)
        _check(checks, "lean:toolchain", v.ok, v.out.strip().splitlines()[0] if v.ok else v.text.strip()[-300:], "qed setup")
        ml = base / ".lake" / "packages" / "mathlib"
        man = {}
        try:
            man = {p["name"]: p for p in json.loads((base / "lake-manifest.json").read_text())["packages"]}
        except Exception:
            pass
        rev = man.get("mathlib", {}).get("inputRev") or man.get("mathlib", {}).get("rev", "?")
        _check(checks, "lean:mathlib", ml.is_dir(), f"mathlib @ {rev}" if ml.is_dir() else "not cloned", "qed setup")
        if not quick and ml.is_dir():
            with file_lock(base / ".lake" / "qed-audit.lock"):
                _check_mathlib_build(checks, base)
    else:
        _check(checks, "lean:toolchain", False, "lake not found", "qed setup")

    py = paths.venv_python()
    if py.exists():
        r = run([py, "-c", "import sympy, numpy; print('sympy', sympy.__version__, 'numpy', numpy.__version__)"])
        _check(checks, "python:falsify_env", r.ok, r.out.strip() or r.text.strip()[-200:], "qed setup")
    else:
        _check(checks, "python:falsify_env", False, f"{py} missing", "qed setup")

    if which("tectonic"):
        tex_ok, tex_detail = True, f"tectonic: {which('tectonic')}"
    elif which("latexmk") and which("xelatex"):
        tex_ok, tex_detail = True, f"latexmk + xelatex: {which('latexmk')}, {which('xelatex')}"
    else:
        tex_ok, tex_detail = False, "no Unicode LaTeX engine found (need tectonic, or latexmk + xelatex)"
    _check(checks, "latex:engine", tex_ok, tex_detail, "qed setup")

    detected = detect_agents()
    skills = sorted(d.name for d in paths.SKILLS.iterdir() if (d / "SKILL.md").exists())
    for name, info in detected.items():
        missing = [s for s in skills if not (Path(info["skills_dir"]) / s / "SKILL.md").exists()]
        _check(checks, f"agent:{name}", not missing,
               f"{AGENTS[name]['label']}: " + ("skills installed" if not missing else "missing " + ", ".join(missing)),
               "qed setup", required=False)
    _check(checks, "cli:on_path", bool(which("qed")), which("qed") or "qed not on PATH",
           "qed setup (then add ~/.local/bin to PATH)", required=False)
    ram = total_ram_gb()
    ram_s = f"{ram:.0f} GiB host" if ram else "unknown RAM"
    _check(checks, "guard:memory", True,
           f"{ram_s}: lean -M {lean_memory_mb() or 'off'} MiB, jobs={default_build_jobs()}, rss_cap={default_rss_budget_mb() or 'off'} MiB",
           required=False)

    ok = all(c["ok"] for c in checks if c["required"])
    return {"ok": ok, "home": str(paths.qed_home()), "checks": checks}


def cmd_doctor(args) -> int:
    report = collect(quick=getattr(args, "quick", False))
    if getattr(args, "json", False):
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
