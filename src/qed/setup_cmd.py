"""`qed setup`: register skills with coding agents and bootstrap the toolchain.

Every step is idempotent, previews with --dry-run, and backs up anything it
would overwrite into $QED_HOME/backups/<timestamp>/.
"""

from __future__ import annotations

import io
import json
import os
import platform
import shutil
import tarfile
import time
from pathlib import Path

from . import paths
from .proc import run, stream, which

ELAN_INIT_URL = "https://elan.lean-lang.org/elan-init.sh"
TECTONIC_API = "https://api.github.com/repos/tectonic-typesetting/tectonic/releases?per_page=20"
PY_PACKAGES = ["sympy", "numpy"]

# name -> (how we detect it, where its skills live)
AGENTS = {
    "claude": {"label": "Claude Code", "bins": ["claude"], "home": "~/.claude", "skills": "~/.claude/skills"},
    "codex": {"label": "Codex", "bins": ["codex"], "home": "~/.codex", "skills": "~/.codex/skills"},
    "antigravity": {"label": "Antigravity", "bins": ["agy", "antigravity"], "home": "~/.gemini/antigravity",
                    "skills": "~/.gemini/antigravity/skills"},
    "cursor": {"label": "Cursor", "bins": ["cursor", "cursor-agent"], "home": "~/.cursor", "skills": "~/.cursor/skills"},
    "agents": {"label": "Shared ~/.agents skills", "bins": [], "home": "~/.agents", "skills": "~/.agents/skills"},
}


class Plan:
    def __init__(self, dry_run: bool, quiet: bool = False):
        self.dry_run = dry_run
        self.quiet = quiet
        self.steps: list[dict] = []
        self.stamp = time.strftime("%Y%m%d-%H%M%S")

    def note(self, area: str, action: str, detail: str, status: str = "planned") -> dict:
        step = {"area": area, "action": action, "detail": detail, "status": status}
        self.steps.append(step)
        if not self.quiet:
            mark = {"planned": "→", "skipped": "-", "failed": "✗", "ok": "✓"}.get(status, "→")
            prefix = "[dry-run] " if self.dry_run and status == "planned" else ""
            print(f"  {mark} {prefix}{area}: {action} — {detail}", flush=True)
        return step

    def summary(self) -> None:
        if self.quiet:
            return
        failed = [s for s in self.steps if s["status"] == "failed"]
        done = [s for s in self.steps if s["status"] == "done"]
        print(f"  {len(done)} action(s) applied, {len(failed)} failed"
              + ("".join(f"\n  ✗ {s['area']}: {s['action']}" for s in failed)))

    @property
    def backup_root(self) -> Path:
        return paths.qed_home() / "backups" / self.stamp


def detect_agents() -> dict:
    found = {}
    for name, spec in AGENTS.items():
        home = Path(spec["home"]).expanduser()
        has_bin = any(which(b) for b in spec["bins"])
        if has_bin or home.is_dir():
            found[name] = {"label": spec["label"], "skills_dir": str(Path(spec["skills"]).expanduser()),
                           "binary": has_bin, "config_dir": home.is_dir()}
    return found


def _same_tree(a: Path, b: Path) -> bool:
    if not b.is_dir():
        return False
    fa = sorted(p.relative_to(a) for p in a.rglob("*") if p.is_file())
    fb = sorted(p.relative_to(b) for p in b.rglob("*") if p.is_file())
    return fa == fb and all((a / f).read_bytes() == (b / f).read_bytes() for f in fa)


def install_skills(plan: Plan, selected: list[str]) -> None:
    skills = sorted(d for d in paths.SKILLS.iterdir() if (d / "SKILL.md").exists())
    for agent in selected:
        dest_root = Path(AGENTS[agent]["skills"]).expanduser()
        for skill in skills:
            dest = dest_root / skill.name
            if _same_tree(skill, dest):
                plan.note(f"agent:{agent}", "skill up to date", str(dest), "ok")
                continue
            if dest.exists() or dest.is_symlink():
                backup = plan.backup_root / agent / skill.name
                plan.note(f"agent:{agent}", "back up existing skill", f"{dest} -> {backup}")
                if not plan.dry_run:
                    backup.parent.mkdir(parents=True, exist_ok=True)
                    shutil.move(str(dest), str(backup))
            step = plan.note(f"agent:{agent}", "install skill", str(dest))
            if not plan.dry_run:
                dest_root.mkdir(parents=True, exist_ok=True)
                shutil.copytree(skill, dest)
                step["status"] = "done"


def link_cli(plan: Plan) -> None:
    target = paths.REPO_ROOT / "bin" / "qed"
    bindir = Path(os.environ.get("QED_BIN_DIR", "~/.local/bin")).expanduser()
    link = bindir / "qed"
    if link.is_symlink() and link.resolve() == target.resolve():
        plan.note("cli", "qed already linked", str(link), "ok")
    else:
        if link.exists() or link.is_symlink():
            backup = plan.backup_root / "bin" / "qed"
            plan.note("cli", "back up existing qed", f"{link} -> {backup}")
            if not plan.dry_run:
                backup.parent.mkdir(parents=True, exist_ok=True)
                shutil.move(str(link), str(backup))
        step = plan.note("cli", "symlink", f"{link} -> {target}")
        if not plan.dry_run:
            bindir.mkdir(parents=True, exist_ok=True)
            link.symlink_to(target)
            step["status"] = "done"
    if str(bindir) not in os.environ.get("PATH", "").split(os.pathsep):
        plan.note("cli", "PATH hint", f'add to your shell profile: export PATH="{bindir}:$PATH"', "skipped")


def setup_lean(plan: Plan, mathlib_modules: list[str] | None) -> bool:
    ok = True
    if which("elan") or which("lake"):
        plan.note("lean", "elan/lake present", which("elan") or which("lake"), "ok")
    else:
        step = plan.note("lean", "install elan (Lean version manager)", f"curl {ELAN_INIT_URL} | sh -s -- -y --default-toolchain none")
        if not plan.dry_run:
            cmd = ["sh", "-c", f"curl -sSfL {ELAN_INIT_URL} | sh -s -- -y --default-toolchain none"]
            rc = run(cmd, timeout=600).rc if plan.quiet else stream(cmd)
            step["status"] = "done" if rc == 0 else "failed"
            ok = ok and rc == 0
    base = paths.lean_base()
    if (base / "lakefile.toml").exists():
        plan.note("lean", "shared Lean project present", str(base), "ok")
    else:
        step = plan.note("lean", "create shared Lean+Mathlib project", str(base))
        if not plan.dry_run:
            base.parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(paths.TEMPLATES / "lean-project", base)
            step["status"] = "done"
    if (base / ".lake" / "packages" / "mathlib").is_dir() and (base / "lake-manifest.json").exists():
        plan.note("lean", "Mathlib sources present", str(base / ".lake/packages/mathlib"), "ok")
    else:
        step = plan.note("lean", "resolve dependencies", "lake update (installs the pinned Lean toolchain, clones Mathlib)")
        if not plan.dry_run and ok:
            env = {"MATHLIB_NO_CACHE_ON_UPDATE": "1"}
            rc = run(["lake", "update"], cwd=base, env=env, timeout=1800).rc if plan.quiet else stream(["lake", "update"], cwd=base, env=env)
            step["status"] = "done" if rc == 0 else "failed"
            ok = ok and rc == 0
    scope = " ".join(mathlib_modules) if mathlib_modules else "(all of Mathlib)"
    step = plan.note("lean", "download precompiled Mathlib cache", f"lake exe cache get {scope}")
    if not plan.dry_run and ok:
        # The cache tool prints thousands of progress updates; keep them in a log file.
        log = paths.qed_home() / "mathlib-cache.log"
        if not plan.quiet:
            print(f"    downloading… (progress in {log}; several GB for all of Mathlib)", flush=True)
        r = run(["lake", "exe", "cache", "get", *(mathlib_modules or [])], cwd=base, timeout=4 * 3600)
        log.write_text(r.text.replace("\r", "\n"))
        rc = r.rc
        if not plan.quiet:
            tail = [ln for ln in r.text.replace("\r", "\n").splitlines() if ln.strip()][-2:]
            print("    " + "\n    ".join(tail), flush=True)
        step["status"] = "done" if rc == 0 else "failed"
        ok = ok and rc == 0
        if rc == 0:
            # Remember which modules are cached: `qed search --check` imports exactly these.
            scope_file = base / ".qed-cache-scope"
            have = scope_file.read_text().split() if scope_file.exists() else []
            scope = ["Mathlib"] if (not mathlib_modules or "Mathlib" in have) else sorted(set(have) | set(mathlib_modules))
            scope_file.write_text("\n".join(scope) + "\n")
    return ok


def setup_python(plan: Plan) -> bool:
    py = paths.venv_python()
    if py.exists():
        chk = run([py, "-c", "import sympy, numpy"])
        if chk.ok:
            plan.note("python", "venv with sympy/numpy present", str(paths.venv_dir()), "ok")
            return True
    step = plan.note("python", "create venv + install", f"{paths.venv_dir()} ({', '.join(PY_PACKAGES)})")
    if plan.dry_run:
        return True
    import sys
    paths.venv_dir().parent.mkdir(parents=True, exist_ok=True)
    r = run([sys.executable, "-m", "venv", paths.venv_dir()])
    if r.ok:
        r = run([py, "-m", "pip", "install", "--quiet", "--disable-pip-version-check", *PY_PACKAGES], timeout=900)
    step["status"] = "done" if r.ok else "failed"
    if not r.ok and not plan.quiet:
        print(r.text[-2000:])
    return r.ok


def _tectonic_asset() -> str | None:
    sysname, machine = platform.system(), platform.machine().lower()
    arch = {"arm64": "aarch64", "aarch64": "aarch64", "x86_64": "x86_64", "amd64": "x86_64"}.get(machine)
    if not arch:
        return None
    if sysname == "Darwin":
        return f"{arch}-apple-darwin.tar.gz"
    if sysname == "Linux":
        return f"{arch}-unknown-linux-musl.tar.gz"
    return None


def setup_latex(plan: Plan) -> bool:
    if which("tectonic"):
        plan.note("latex", "tectonic present", which("tectonic"), "ok")
        return True
    if which("latexmk") and which("xelatex"):
        plan.note("latex", "latexmk + xelatex present", f"{which('latexmk')}, {which('xelatex')}", "ok")
        return True
    suffix = _tectonic_asset()
    if not suffix:
        plan.note("latex", "unsupported platform for auto-install", "install tectonic or TeX Live manually", "failed")
        return False
    step = plan.note("latex", "download tectonic", f"latest release (*{suffix}) -> {paths.tools_bin()}")
    if plan.dry_run:
        return True
    try:
        from .net import fetch
        token = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
        headers = {"Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json"} if token else None
        releases = json.loads(fetch(TECTONIC_API, headers=headers))
        url = next(a["browser_download_url"] for rel in releases if rel["tag_name"].startswith("tectonic@")
                   for a in rel["assets"] if a["name"].endswith(suffix))
        paths.tools_bin().mkdir(parents=True, exist_ok=True)
        binary = paths.tools_bin() / "tectonic"
        with tarfile.open(fileobj=io.BytesIO(fetch(url, timeout=600))) as tf:
            member = next(m for m in tf.getmembers() if Path(m.name).name == "tectonic" and m.isfile())
            with tf.extractfile(member) as source:
                binary.write_bytes(source.read())
        binary.chmod(0o755)
        step["status"] = "done"
        step["detail"] = url
        return True
    except Exception as e:  # network or archive layout problems
        step["status"] = "failed"
        if not plan.quiet:
            print(f"    tectonic install failed: {e}\n    install it manually: https://tectonic-typesetting.github.io/")
        return False


def cmd_setup(args) -> int:
    plan = Plan(args.dry_run, quiet=bool(args.json))
    skip = set(filter(None, (args.skip or "").split(",")))
    unknown = skip - {"agents", "cli", "lean", "python", "latex", "doctor"}
    if unknown:
        print(f"qed setup: unknown --skip value(s): {', '.join(sorted(unknown))}")
        return 2
    detected = detect_agents()
    if not args.json:
        print(f"QED setup{' (dry run — nothing will be changed)' if args.dry_run else ''}")
        print(f"  home: {paths.qed_home()}")
        print("  detected agents: " + (", ".join(v["label"] for v in detected.values()) or "none"))
    ok = True
    if "agents" not in skip:
        if args.agents in (None, "auto"):
            selected = list(detected)
        elif args.agents == "all":
            selected = list(AGENTS)
        elif args.agents == "none":
            selected = []
        else:
            selected = [a.strip() for a in args.agents.split(",") if a.strip()]
            bad = [a for a in selected if a not in AGENTS]
            if bad:
                print(f"qed setup: unknown agent(s): {', '.join(bad)} (known: {', '.join(AGENTS)})")
                return 2
        install_skills(plan, selected)
    if "cli" not in skip:
        link_cli(plan)
    if "python" not in skip:
        ok = setup_python(plan) and ok
    if "latex" not in skip:
        ok = setup_latex(plan) and ok
    if "lean" not in skip:
        modules = [m for m in (args.mathlib_modules or "").replace(",", " ").split() if m] or None
        ok = setup_lean(plan, modules) and ok
    if not args.dry_run:
        paths.qed_home().mkdir(parents=True, exist_ok=True)
        (paths.qed_home() / "setup-log.json").write_text(json.dumps(
            {"time": plan.stamp, "repo": str(paths.REPO_ROOT), "steps": plan.steps}, indent=2))
    if args.json:
        payload = {"ok": ok, "dry_run": args.dry_run, "agents": detected, "steps": plan.steps}
        if not args.dry_run and ok and "doctor" not in skip:
            from .doctor import collect
            doc = collect(quick=False)
            payload["doctor"] = doc
            payload["ok"] = ok = ok and doc["ok"]
        print(json.dumps(payload, indent=2))
        return 0 if (args.dry_run or ok) else 1
    if args.dry_run:
        print("Dry run complete. Re-run without --dry-run to apply.")
        return 0
    plan.summary()
    if not ok:
        print("Setup finished with failures (see ✗ above). Run `qed doctor` for a diagnosis.")
        return 1
    if "doctor" not in skip:
        from .doctor import cmd_doctor
        return cmd_doctor(type("A", (), {"json": False, "quick": False})())
    return 0
