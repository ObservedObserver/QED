"""`qed setup`: register skills with coding agents and bootstrap the toolchain.

Preview changes with --dry-run. Backups of replaced skills live under
$QED_HOME/backups/<timestamp>/.
"""

from __future__ import annotations

import fcntl
import hashlib
import io
import json
import os
import platform
import re
import secrets
import shlex
import shutil
import sys
import tarfile
import tempfile
import time
from contextlib import contextmanager, nullcontext, suppress
from pathlib import Path

from . import __version__, net, paths, shell_rc
from .cache_cmd import check_cache_space, download_mathlib_cache
from .harnesses import HARNESSES, active_skills_dirs, detect_harnesses, unique_backup_path
from .proc import file_lock, run, which
from .runtime import (BUNDLE, IGNORE, atomic_write, bundle_hash, is_qed_link, read_manifest,
                      remove_path, runtime_mode, tree_hash, working_qed)

ELAN_INIT_URL = "https://elan.lean-lang.org/elan-init.sh"
TECTONIC_VERSION = "0.17.0"
_RELEASE = f"https://github.com/tectonic-typesetting/tectonic/releases/download/tectonic%40{TECTONIC_VERSION}/tectonic-{TECTONIC_VERSION}-"
TECTONIC_ASSETS = {
    ("Darwin", "aarch64"): (_RELEASE + "aarch64-apple-darwin.tar.gz", "a3f1cac7c5678f01661a92212f58480ae3b0634115d880dbc59e2953ded45667"),
    ("Darwin", "x86_64"): (_RELEASE + "x86_64-apple-darwin.tar.gz", "7c90ef5b6ddb1eb1937e4337add5237b79338e4b9676459fa91187d24d6cdf80"),
    ("Linux", "aarch64"): (_RELEASE + "aarch64-unknown-linux-musl.tar.gz", "b10954a95404f3ab2328d2fa59a5ebab8e657f893fab096f98be8db7c0c979b8"),
    ("Linux", "x86_64"): (_RELEASE + "x86_64-unknown-linux-musl.tar.gz", "8533d07f9ccbd7a65824b9e0459041bca34af1eb33daba48f59215593753a3b7"),
}
PY_PACKAGES = ["sympy", "numpy"]


class Plan:
    def __init__(self, dry_run: bool, quiet: bool = False):
        self.dry_run = dry_run
        self.quiet = quiet
        self.steps: list[dict] = []
        self.stamp = time.strftime("%Y%m%d-%H%M%S")
        self._backup_roots: dict[str, Path] = {}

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

    def ensure_backup_root(self, prefix: str = "") -> Path:
        if prefix in self._backup_roots:
            return self._backup_roots[prefix]
        base = paths.qed_home() / "backups"
        name = f"{prefix}{self.stamp}"
        candidate = base / name
        suffix = 2
        if self.dry_run:
            while candidate.exists() or candidate.is_symlink():
                candidate = base / f"{name}-{suffix}"
                suffix += 1
        else:
            base.mkdir(parents=True, exist_ok=True)
            while True:
                try:
                    candidate.mkdir(exist_ok=False)
                    (candidate / ".qed-managed").touch()
                    break
                except FileExistsError:
                    candidate = base / f"{name}-{suffix}"
                    suffix += 1
        self._backup_roots[prefix] = candidate
        return candidate

    @property
    def backup_root(self) -> Path:
        return self.ensure_backup_root("")


def select_agents(option, detected):
    if option in (None, "auto"):
        return list(detected)
    if option == "all":
        return list(HARNESSES)
    if option == "none":
        return []
    selected = list(dict.fromkeys(s.strip() for s in option.split(",") if s.strip()))
    unknown = set(selected) - HARNESSES.keys()
    if unknown:
        raise ValueError(f"unknown agent(s): {', '.join(sorted(unknown))} (known: {', '.join(HARNESSES)})")
    return selected


def bundled_skills() -> dict[str, str]:
    return {p.name: tree_hash(p) for p in sorted(paths.SKILLS.iterdir()) if (p / "SKILL.md").is_file()}


def install_skills(plan: Plan, selected: list[str], records: dict) -> None:
    bundled = bundled_skills()
    for agent in selected:
        for root in active_skills_dirs(HARNESSES[agent]):
            for name, digest in bundled.items():
                dest = root / name
                if dest.is_dir() and not dest.is_symlink() and tree_hash(dest) == digest:
                    plan.note(f"agent:{agent}", "skill up to date", str(dest), "ok")
                else:
                    if dest.exists() or dest.is_symlink():
                        backup = unique_backup_path(plan.backup_root, dest)
                        plan.note(f"agent:{agent}", "back up existing skill", f"{dest} -> {backup}")
                        if not plan.dry_run:
                            backup.parent.mkdir(parents=True, exist_ok=True)
                            shutil.move(str(dest), str(backup))
                    step = plan.note(f"agent:{agent}", "install skill", str(dest))
                    if not plan.dry_run:
                        root.mkdir(parents=True, exist_ok=True)
                        shutil.copytree(paths.SKILLS / name, dest)
                        step["status"] = "done"
                records[str(dest.absolute())] = dict(harness=agent, skill=name, version=__version__, hash=digest)


def _managed_app(app: Path, manifest: dict | None = None) -> bool:
    if app.is_symlink() or not app.is_dir():
        return False
    if (app / ".qed-managed").is_file():
        return True
    if (app / "src/qed/__init__.py").is_file() and (app / "bin/qed").is_file():
        return True
    return bool(manifest and manifest.get("runtime_mode") == "app"
                and app.resolve() == paths.app_dir().resolve()
                and (app / "src/qed/__init__.py").is_file())


def materialize_app(plan: Plan, manifest: dict | None = None) -> Path:
    app = paths.app_dir()
    target = app / "bin/qed"
    src = paths.REPO_ROOT
    manifest = read_manifest() if manifest is None else manifest
    if (app.exists() or app.is_symlink()) and not _managed_app(app, manifest):
        raise ValueError(f"cannot install QED over an unrecognized app at {app}")
    # Recover the old install if a previous process stopped between the two renames.
    if not plan.dry_run:
        app.parent.mkdir(parents=True, exist_ok=True)
        for path in sorted(app.parent.iterdir()):
            if re.fullmatch(r"app\.(old|staging)\.[A-Za-z0-9_.-]+", path.name) and _managed_app(path):
                if path.name.startswith("app.old.") and not app.exists():
                    path.rename(app)
                else:
                    remove_path(path)
    launchers = ("bin/qed", "bin/qed.js")
    if src.resolve() == app.resolve() or (app.is_dir() and bundle_hash(src) == bundle_hash(app)):
        if all((app / launcher).is_file() and os.access(app / launcher, os.X_OK) for launcher in launchers):
            plan.note("cli", "app runtime up to date", str(app), "ok")
        else:
            step = plan.note("cli", "repair launcher permissions", str(app))
            if not plan.dry_run:
                for launcher in launchers:
                    (app / launcher).chmod(0o755)
                step["status"] = "done"
        return target
    step = plan.note("cli", "install app runtime", str(app))
    if plan.dry_run:
        return target

    stage = Path(tempfile.mkdtemp(prefix=f"app.staging.{os.getpid()}.", dir=app.parent))
    old = None
    try:
        (stage / ".qed-managed").touch()
        for name in BUNDLE:
            child = src / name
            if child.is_dir():
                shutil.copytree(child, stage / name, ignore=shutil.ignore_patterns(*IGNORE), symlinks=True)
            else:
                shutil.copy2(child, stage / name)
        for launcher in launchers:
            (stage / launcher).chmod(0o755)
        if app.exists() or app.is_symlink():
            while True:
                candidate = app.with_name(f"app.old.{os.getpid()}.{secrets.token_hex(4)}")
                if not candidate.exists() and not candidate.is_symlink():
                    old = candidate
                    break
            app.rename(old)
        try:
            stage.rename(app)
        except BaseException:
            if old is not None and (old.exists() or old.is_symlink()):
                old.rename(app)
            raise
        if old is not None:
            try:
                remove_path(old)
            except OSError as exc:
                plan.note("cli", "could not remove previous app", f"{old}: {exc}", "skipped")
    finally:
        remove_path(stage)
    step["status"] = "done"
    return target


def find_external_qed() -> str | None:
    candidate = paths.user_which("qed", (paths.tools_bin(), paths.bin_dir()), persistent=True)
    return candidate if working_qed(candidate) else None


def resolve_cli_path_dir() -> tuple[Path, bool]:
    link = paths.bin_dir() / "qed"
    foreign = (link.exists() or link.is_symlink()) and not is_qed_link(link)
    directory = paths.tools_bin() if foreign else link.parent
    persistent = {resolved for _, resolved in paths.user_path_dirs(persistent=True)}
    winner = paths.user_which("qed", persistent=True)
    if foreign:
        return directory, working_qed(winner)
    return directory, working_qed(winner) or (winner is None and directory.resolve() in persistent) or bool(find_external_qed())


def _ensure_link(plan, link: Path, target: Path) -> bool:
    if link.is_symlink() and link.exists() and link.resolve() == target.resolve():
        plan.note("cli", "qed already linked", str(link), "ok")
        return True
    if (link.exists() or link.is_symlink()) and not is_qed_link(link):
        fallback = paths.tools_bin() / "qed"
        alternative = target if link == fallback else fallback
        status = "failed" if link == fallback else "skipped"
        plan.note("cli", "foreign qed left untouched", f"{link} is not managed by QED; use {alternative}", status)
        return False
    step = plan.note("cli", "symlink", f"{link} -> {target}")
    if not plan.dry_run:
        link.parent.mkdir(parents=True, exist_ok=True)
        if is_qed_link(link):
            link.unlink()
        link.symlink_to(target.absolute())
        step["status"] = "done"
    return True


def link_cli(plan: Plan, manifest: dict | None = None) -> bool:
    fallback = paths.tools_bin() / "qed"
    planned_target = paths.REPO_ROOT / "bin/qed" if runtime_mode() == "repo" else paths.app_dir() / "bin/qed"
    if (fallback.exists() or fallback.is_symlink()) and not is_qed_link(fallback):
        plan.note("cli", "foreign qed left untouched", f"{fallback} is not managed by QED; use {planned_target}", "failed")
        return False
    target = planned_target if runtime_mode() == "repo" else materialize_app(plan, manifest)
    if not _ensure_link(plan, fallback, target):
        return False
    link = paths.bin_dir() / "qed"
    shared_bin = link.parent.resolve() == fallback.parent.resolve()
    external = find_external_qed()
    if external:
        plan.note("cli", "qed already on PATH", external, "ok")
        if not shared_bin and is_qed_link(link):
            step = plan.note("cli", "remove stale qed link", str(link))
            if not plan.dry_run:
                link.unlink()
                step["status"] = "done"
        return True
    if not shared_bin:
        _ensure_link(plan, link, target)
    directory, on_path = resolve_cli_path_dir()
    if not on_path:
        plan.note("cli", "PATH hint", f'add to your shell profile: export PATH={shlex.quote(str(directory))}:"$PATH"', "skipped")
    return True


def setup_lean(plan: Plan, mathlib_modules: list[str] | None) -> bool:
    base = paths.lean_base()
    try:
        check_cache_space(base, mathlib_modules)
    except ValueError as exc:
        plan.note("lean", "check disk space", str(exc), "failed")
        return False
    ok = True
    if which("elan") or which("lake"):
        plan.note("lean", "elan/lake present", which("elan") or which("lake"), "ok")
    else:
        step = plan.note("lean", "install elan (Lean version manager)", f"curl {ELAN_INIT_URL} | sh -s -- -y --default-toolchain none")
        if not plan.dry_run:
            cmd = ["sh", "-c", f"curl -sSfL {ELAN_INIT_URL} | sh -s -- -y --default-toolchain none"]
            rc = run(cmd, timeout=600, on_output=None if plan.quiet else print, combine_stderr=True).rc
            step["status"] = "done" if rc == 0 else "failed"
            ok = ok and rc == 0
    if (base / "lakefile.toml").exists():
        plan.note("lean", "shared Lean project present", str(base), "ok")
    else:
        step = plan.note("lean", "create shared Lean+Mathlib project", str(base))
        if not plan.dry_run:
            base.parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(paths.TEMPLATES / "lean-project", base)
            (base / ".qed-managed").touch()
            step["status"] = "done"
    with nullcontext() if plan.dry_run else file_lock(base / ".lake/qed-audit.lock"):
        if (base / ".lake/packages/mathlib").is_dir() and (base / "lake-manifest.json").exists():
            plan.note("lean", "Mathlib sources present", str(base / ".lake/packages/mathlib"), "ok")
        else:
            step = plan.note("lean", "resolve dependencies", "lake update (installs the pinned Lean toolchain, clones Mathlib)")
            if not plan.dry_run and ok:
                result = run(["lake", "update"], cwd=base, env={"MATHLIB_NO_CACHE_ON_UPDATE": "1"}, timeout=1800,
                             on_output=None if plan.quiet else print, combine_stderr=True)
                ok = result.ok
                step["status"] = "done" if ok else "failed"
    command = " ".join(["lake exe cache get", *(mathlib_modules or [])])
    step = plan.note("lean", "download precompiled Mathlib cache", command)
    if not plan.dry_run and ok:
        result = download_mathlib_cache(base, mathlib_modules, quiet=plan.quiet)
        ok = result.ok
        step["status"] = "done" if ok else "failed"
        if not ok:
            step["detail"] = result.text[-2000:] or f"lake exited {result.rc}"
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
    venv = paths.venv_dir()
    try:
        venv.mkdir(parents=True)
    except FileExistsError:
        if not venv.is_dir():
            raise
    else:
        (venv / ".qed-managed").touch()
    r = run([sys.executable, "-m", "venv", venv])
    if not r.ok and any(msg in r.text for msg in ("ensurepip", "python3-venv", "No module named venv")):
        hint = "On Debian/Ubuntu, install venv support: sudo apt install python3-venv"
        step["detail"] += f". {hint}"
        if not plan.quiet:
            print(hint)
    if r.ok:
        r = run([py, "-m", "pip", "install", "--quiet", "--disable-pip-version-check", *PY_PACKAGES], timeout=900)
    step["status"] = "done" if r.ok else "failed"
    if not r.ok and not plan.quiet:
        print(r.text[-2000:])
    return r.ok


def setup_latex(plan: Plan, manifest: dict) -> bool:
    if which("tectonic"):
        plan.note("latex", "tectonic present", which("tectonic"), "ok")
        return True
    if which("latexmk") and which("xelatex"):
        plan.note("latex", "latexmk + xelatex present", f"{which('latexmk')}, {which('xelatex')}", "ok")
        return True
    machine = platform.machine().lower()
    arch = {"arm64": "aarch64", "amd64": "x86_64"}.get(machine, machine)
    asset = TECTONIC_ASSETS.get((platform.system(), arch))
    if not asset:
        plan.note("latex", "unsupported platform for auto-install", "install tectonic or TeX Live manually", "failed")
        return False
    url, expected = asset
    step = plan.note("latex", "download tectonic", f"{url} -> {paths.tools_bin()}")
    if plan.dry_run:
        return True
    try:
        data = net.fetch(url, timeout=600)
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError("Tectonic archive SHA-256 mismatch")
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            member = next((m for m in archive if m.isfile() and Path(m.name).name == "tectonic"), None)
            if member is None:
                raise ValueError("archive lacks a tectonic binary")
            directory = paths.tools_bin()
            directory.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(member) as src, tempfile.NamedTemporaryFile(dir=directory, delete=False) as tmp:
                try:
                    shutil.copyfileobj(src, tmp)
                    tmp.close()
                    os.chmod(tmp.name, 0o755)
                    binary = directory / "tectonic"
                    os.replace(tmp.name, binary)
                finally:
                    Path(tmp.name).unlink(missing_ok=True)
        manifest["tectonic"] = str(binary)
        step["status"] = "done"
        return True
    except (OSError, RuntimeError, ValueError, tarfile.TarError, EOFError) as exc:
        step.update(status="failed", detail=str(exc))
        if not plan.quiet:
            print(f"    tectonic install failed: {exc}")
        return False


def _parse_version(v: str) -> tuple[int, ...]:
    match = re.match(r"\d+(?:\.\d+)*", v)
    return tuple(map(int, match.group().split("."))) if match else ()


@contextmanager
def _setup_lock(dry_run: bool, purge: bool = False):
    if dry_run:
        yield
        return
    home = paths.qed_home()
    lock = home / ".setup.lock"
    # Hold the directory inode across file-lock release and purge. A waiting
    # setup must reopen the directory if purge removed it while it waited.
    while True:
        home.mkdir(parents=True, exist_ok=True)
        try:
            fd = os.open(home, os.O_RDONLY | os.O_DIRECTORY)
        except FileNotFoundError:
            continue
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            try:
                current = home.stat()
            except FileNotFoundError:
                continue
            if not os.path.samestat(os.fstat(fd), current):
                continue
            with file_lock(lock):
                yield
            if purge:
                lock.unlink(missing_ok=True)
                try:
                    home.rmdir()
                except OSError:
                    pass
            return
        finally:
            os.close(fd)


def _save_manifest(manifest, stamp):
    previous = read_manifest()
    previous.pop("updated_at", None)
    content = {key: value for key, value in manifest.items() if key != "updated_at"}
    if content != previous:
        atomic_write(paths.install_manifest(), json.dumps(dict(content, updated_at=stamp), indent=2))


def _update_shell_path(plan, manifest):
    directory, _ = resolve_cli_path_dir()
    target = shell_rc.detect_shell_target()
    if target:
        shell, profile = target
        profile = profile.absolute()
        status, detail = shell_rc.upsert_path_block(shell, profile, directory, dry_run=plan.dry_run)
        plan.note("cli", "shell PATH", detail, status)
        if status in ("ok", "done"):
            profiles = manifest.setdefault("shell_profiles", [])
            if str(profile) not in profiles:
                profiles.append(str(profile))
    else:
        plan.note("cli", "unsupported shell", f"use {directory / 'qed'} directly", "skipped")


def apply_setup(plan, args, skip, selected, modules):
    manifest = read_manifest()
    mode = runtime_mode()
    if (mode == "app" and paths.REPO_ROOT.resolve() != paths.app_dir().resolve()
            and _parse_version(manifest.get("version", "")) > _parse_version(__version__) and not args.force):
        plan.note("cli", "newer QED already installed", "use npx -y qed-agents@latest setup --yes or pass --force", "failed")
        return False
    records = manifest.get("skills", {})
    cli_ok = "cli" not in skip and link_cli(plan, manifest)
    ok = "cli" in skip or cli_ok
    if not plan.dry_run:
        # A skills-only repair must preserve the installed runtime's version and hash.
        if cli_ok:
            root = paths.app_dir() if mode == "app" else paths.REPO_ROOT
            manifest.update(version=__version__, runtime_mode=mode, app_hash=bundle_hash(root) if root.is_dir() else None)
        manifest.update(schema_version=1, skills=records)
    try:
        if cli_ok and args.add_path and not find_external_qed():
            _update_shell_path(plan, manifest)
        if "agents" in skip:
            if not records:
                manifest["skills_managed_externally"] = True
        elif selected:
            install_skills(plan, selected, records)
            manifest.pop("skills_managed_externally", None)
        if "python" not in skip:
            ok = setup_python(plan) and ok
        if "latex" not in skip:
            ok = setup_latex(plan, manifest) and ok
        if "lean" not in skip:
            ok = setup_lean(plan, modules) and ok
    finally:
        if not plan.dry_run:
            _save_manifest(manifest, plan.stamp)
    if not plan.dry_run:
        atomic_write(paths.qed_home() / "setup-log.json", json.dumps(
            {"time": plan.stamp, "repo": str(paths.REPO_ROOT), "steps": plan.steps}, indent=2))
    return ok


def _usage_error(message, as_json):
    if as_json:
        print(json.dumps({"ok": False, "error": message}))
    else:
        print(message, file=sys.stderr)
    return 2


def is_interactive(args, stdin=None, stdout=None) -> bool:
    if args.yes or args.json or args.dry_run:
        return False
    if os.environ.get("CI") or os.environ.get("TERM") == "dumb" or os.environ.get("QED_NONINTERACTIVE") == "1":
        return False
    return (stdin or sys.stdin).isatty() and (stdout or sys.stdout).isatty()


def run_wizard(args, detected, skip, *, input_fn=input, output_fn=print) -> tuple[bool, list[str], str | None, set[str], bool]:
    skip = set(skip)
    selected = [] if "agents" in skip else select_agents(args.agents, detected)
    if "agents" not in skip and args.agents is None:
        output_fn("Detected agents: " + (", ".join(detected) or "none"))
        output_fn("Other agents: " + (", ".join(name for name in HARNESSES if name not in detected) or "none"))
        while True:
            choice = input_fn("Agents (Enter for detected, all, none, or a comma list): ").strip()
            try:
                selected = select_agents(choice or "auto", detected)
                break
            except ValueError as exc:
                output_fn(str(exc))

    profile = args.profile
    if "lean" not in skip and profile is None and args.mathlib_modules is None:
        base = paths.lean_base().absolute()
        while not base.is_dir():
            base = base.parent
        output_fn(f"Mathlib cache ({shutil.disk_usage(base).free / 1024**3:.1f} GiB free)")
        output_fn("[1] Quick: Mathlib.Tactic (~2.6 GB)   [2] Full (~7 GB)   [3] Skip Lean and LaTeX")
        while True:
            choice = input_fn("Mathlib profile [1]: ").strip() or "1"
            if choice in ("1", "2", "3"):
                break
            output_fn("Choose 1, 2 or 3.")
        if choice == "3":
            skip.update(("lean", "latex"))
        else:
            profile = "quick" if choice == "1" else "full"

    def confirm(prompt):
        while True:
            answer = input_fn(prompt).strip().lower()
            if answer in ("", "y", "yes", "n", "no"):
                return answer in ("", "y", "yes")
            output_fn("Enter y or n.")

    add_path = bool(args.add_path) and "cli" not in skip
    if "cli" not in skip and args.add_path is None:
        directory, on_path = resolve_cli_path_dir()
        target = shell_rc.detect_shell_target()
        if not on_path and target:
            add_path = confirm(f"Add {directory} to PATH in {target[1]}? [Y/n]: ")
    cache = "deferred" if "lean" in skip else (args.mathlib_modules or profile or "quick")
    output_fn(f"Install: agents={', '.join(selected) or 'none'}, "
              f"Mathlib={cache}, "
              f"edit PATH={'yes' if add_path else 'no'}, skip={', '.join(sorted(skip)) or 'none'}")
    return confirm("Proceed? [Y/n]: "), selected, profile, skip, add_path


def cmd_setup(args) -> int:
    if (hasattr(os, "geteuid") and os.geteuid() == 0 and os.environ.get("SUDO_USER")
            and os.environ.get("QED_ALLOW_ROOT") != "1"):
        return _usage_error("qed setup: run as your own user, without sudo", args.json)
    if args.profile == "full" and args.mathlib_modules is not None:
        return _usage_error("qed setup: --profile full conflicts with --mathlib-modules", args.json)
    plan = Plan(args.dry_run, quiet=bool(args.json))
    skip = set(filter(None, (args.skip or "").split(",")))
    unknown = skip - {"agents", "cli", "lean", "python", "latex", "doctor"}
    if unknown:
        return _usage_error(f"qed setup: unknown --skip value(s): {', '.join(sorted(unknown))}", args.json)
    detected = detect_harnesses()
    if not args.json:
        print(f"QED setup{' (dry run — nothing will be changed)' if args.dry_run else ''}")
        print(f"  home: {paths.qed_home()}")
        print("  detected agents: " + (", ".join(v["label"] for v in detected.values()) or "none"))
    try:
        if is_interactive(args):
            proceed, selected, args.profile, skip, args.add_path = run_wizard(args, detected, skip)
            if not proceed:
                return 0
        else:
            selected = select_agents(args.agents, detected) if "agents" not in skip else []
    except ValueError as exc:
        return _usage_error(f"qed setup: {exc}", args.json)
    modules = (args.mathlib_modules or "").replace(",", " ").split()
    if not modules and args.profile != "full":
        modules = ["Mathlib.Tactic"]
    try:
        with _setup_lock(plan.dry_run):
            ok = apply_setup(plan, args, skip, selected, modules or None)
    except (ValueError, OSError) as exc:
        plan.note("setup", "installation failed", str(exc), "failed")
        ok = False
    deferred = skip & {"lean", "latex", "python"}
    report = None
    if ok and not plan.dry_run and "doctor" not in skip:
        from .doctor import collect, show_report
        report = collect(quick=("lean" in deferred), deferred=deferred)
        ok = report["ok"]
    if args.json:
        payload = {"ok": ok, "dry_run": args.dry_run, "agents": detected, "steps": plan.steps}
        if report is not None:
            payload["doctor"] = report
        print(json.dumps(payload, indent=2))
        return 0 if ok else 1
    if args.dry_run and ok:
        print("Dry run complete. Re-run without --dry-run to apply.")
        return 0
    plan.summary()
    if report is not None:
        show_report(report)
    if not ok:
        print("Setup finished with failures. Run `qed doctor` for a diagnosis.")
        return 1
    if deferred:
        print("Partial install: proofs cannot be verified until you run 'qed setup --yes'.")
    print("Next steps")
    print("  Registered agents: " + (", ".join(HARNESSES[n].label for n in selected) or "none this run"))
    for step in plan.steps:
        if step["action"] == "shell PATH" and step["status"] == "done":
            print(f"  In your shell, run: source {shlex.quote(step['detail'])}")
    print('  Restart your agent and ask: "Use QED to prove that the sum of two even numbers is even."')
    return 0


def _managed_base(base: Path) -> bool:
    if (base / ".qed-managed").is_file():
        return True
    if (base.resolve() != (paths.qed_home() / "lean-base").resolve()
            or (base.parent / "problem.md").exists() or not (base / "lakefile.toml").is_file()):
        return False
    template = paths.TEMPLATES / "lean-project"
    modules = ("Research.lean", "Research/Basic.lean")
    for name in modules:
        module = base / name
        if not module.is_file() or module.read_bytes() != (template / name).read_bytes():
            return False
    # Dependencies have their own Lean sources. Everywhere else, only the two
    # template module paths can belong to an unmarked legacy installation.
    def scan_failed(error):
        raise error

    template_paths = {base / name for name in modules}
    for directory, dirs, files in os.walk(base, onerror=scan_failed):
        root = Path(directory)
        if root == base:
            dirs[:] = [name for name in dirs if name != ".lake"]
        if any(root / name not in template_paths for name in files if name.endswith(".lean")):
            return False
    return True


def _inside_elan(path: Path) -> bool:
    location = path.resolve()
    return any(location.is_relative_to(root.resolve()) for root in (Path.home() / ".elan", paths.elan_bin().parent))


def _uninstall_skills(plan, selected, manifest, purge):
    bundled = bundled_skills()
    records = manifest.get("skills", {})
    shared = {Path(path).resolve() for path, record in records.items() if record["harness"] not in selected}
    candidates = {root / name for agent in selected for root in active_skills_dirs(HARNESSES[agent]) for name in bundled}
    for path, record in records.items():
        dest = Path(path)
        if (record["harness"] in selected and dest.is_absolute() and dest.name == record["skill"]
                and dest.name.startswith("qed-") and ".." not in dest.parts):
            candidates.add(dest)
    for dest in sorted(candidates):
        record = records.get(str(dest))
        if record and record["harness"] not in selected:
            continue
        if shared and dest.resolve() in shared:
            plan.note("agents", "shared skill kept for other harness", str(dest), "skipped")
            records.pop(str(dest), None)
            continue
        if not dest.exists() and not dest.is_symlink():
            records.pop(str(dest), None)
            continue
        if _inside_elan(dest.parent):
            plan.note("agents", "keep elan directory", str(dest), "skipped")
            continue
        digest = tree_hash(dest) if dest.is_dir() and not dest.is_symlink() else None
        matches_bundle = digest is not None and digest == bundled.get(dest.name)
        legacy_untracked = (not paths.install_manifest().exists()) and (paths.qed_home() / "setup-log.json").exists()
        if not record and (not legacy_untracked or manifest.get("skills_managed_externally") or not matches_bundle):
            plan.note("agents", "foreign skill left untouched", str(dest), "skipped")
            continue
        if record and not matches_bundle and digest != record["hash"] and not purge:
            backup_root = plan.ensure_backup_root("uninstall-")
            backup = unique_backup_path(backup_root, dest)
            step = plan.note("agents", "back up modified skill", f"{dest} -> {backup}")
            if not plan.dry_run:
                backup.parent.mkdir(parents=True, exist_ok=True)
                shutil.move(str(dest), str(backup))
                step["status"] = "done"
        elif not _remove_owned(plan, dest):
            continue
        records.pop(str(dest), None)


def _remove_owned(plan, path) -> bool:
    location = path.parent.resolve() / path.name
    elan_roots = (Path.home() / ".elan", paths.elan_bin().parent)
    foreign = paths.bin_dir() / "qed"
    if (_inside_elan(location.parent) or any(root.resolve().is_relative_to(location) for root in elan_roots)
            or (foreign.parent.resolve().is_relative_to(location) and (foreign.exists() or foreign.is_symlink())
                and not is_qed_link(foreign))):
        plan.note("uninstall", "keep directory containing external tools", str(path), "skipped")
        return False
    if path.exists() or path.is_symlink():
        step = plan.note("uninstall", "remove", str(path))
        if not plan.dry_run:
            remove_path(path)
            step["status"] = "done"
    return True


def _uninstall_runtime(plan, manifest, purge, *, remove_profiles=True):
    home = paths.qed_home()
    base = paths.lean_base()
    if purge:
        if not home.resolve().is_relative_to(base.resolve()) and _managed_base(base):
            lock = base / ".lake/qed-audit.lock"
            with file_lock(lock) if lock.parent.is_dir() and not plan.dry_run else nullcontext():
                _remove_owned(plan, base)
        backups = home / "backups"
        if backups.is_dir() and not backups.is_symlink():
            for child in backups.iterdir():
                if not child.is_dir() or child.is_symlink():
                    continue
                managed = (child / ".qed-managed").is_file() or (
                    home.name == ".qed" and bool(re.fullmatch(r"(?:uninstall-)?\d{8}-\d{6}(?:-\d+)?", child.name))
                )
                if managed:
                    _remove_owned(plan, child)
            if not plan.dry_run:
                with suppress(OSError):
                    backups.rmdir()
    else:
        cache = Path.home() / ".cache/mathlib"
        detail = f"keeping lean-base at {base} and backups; use --purge to remove QED data"
        if cache.exists():
            detail += f"; external cache at {cache}"
        plan.note("uninstall", "retained data", detail, "skipped")
    for link in (paths.bin_dir() / "qed", paths.tools_bin() / "qed"):
        if is_qed_link(link):
            _remove_owned(plan, link)
    binary = paths.tools_bin() / "tectonic"
    legacy_tools = home.name == ".qed" and not binary.parent.is_symlink()
    if (manifest.get("tectonic") == str(binary) or legacy_tools) and (binary.is_file() or binary.is_symlink()):
        _remove_owned(plan, binary)
    if not plan.dry_run:
        try:
            paths.tools_bin().rmdir()
        except OSError:
            pass
    venv = paths.venv_dir()
    if (venv / ".qed-managed").is_file() or (home.name == ".qed" and (venv / "pyvenv.cfg").is_file()):
        _remove_owned(plan, venv)
    cache = home / "cache"
    if cache.is_dir() and not cache.is_symlink():
        for child in cache.iterdir():
            if (child.name == ".index.lock" or child.match("decl-index-*.jsonl*")) and child.is_file():
                _remove_owned(plan, child)
        if not plan.dry_run:
            with suppress(OSError):
                cache.rmdir()
    for name in ("setup-log.json", "mathlib-cache.log"):
        _remove_owned(plan, home / name)
    remaining_profiles = []
    for profile in manifest.get("shell_profiles", []):
        if remove_profiles:
            status, detail = shell_rc.remove_path_block(Path(profile), dry_run=plan.dry_run)
            plan.note("uninstall", "shell PATH", detail, status)
            if status != "skipped":
                continue
        remaining_profiles.append(profile)
    if manifest.get("skills") or remaining_profiles:
        if not plan.dry_run:
            remaining = {"schema_version": 1, "skills": manifest.get("skills", {})}
            if remaining_profiles:
                remaining["shell_profiles"] = remaining_profiles
            if manifest.get("skills_managed_externally"):
                remaining["skills_managed_externally"] = True
            _save_manifest(remaining, plan.stamp)
    else:
        _remove_owned(plan, paths.install_manifest())
    plan.note("uninstall", "Lean version manager", "~/.elan left untouched; run 'elan self uninstall' to remove Lean", "skipped")
    if _managed_app(paths.app_dir(), manifest):
        _remove_owned(plan, paths.app_dir())


def cmd_uninstall(args) -> int:
    # All implementation modules are imported at startup: this command may remove its own package.
    plan = Plan(args.dry_run, quiet=args.json)
    home = paths.qed_home()
    try:
        selected = select_agents(args.agents, detect_harnesses())
    except ValueError as exc:
        return _usage_error(f"qed uninstall: {exc}", args.json)
    try:
        if _inside_elan(home):
            raise ValueError("QED_HOME points inside elan; check QED_HOME before uninstalling")
        with _setup_lock(plan.dry_run, purge=args.purge):
            manifest = read_manifest()
            _uninstall_skills(plan, selected, manifest, args.purge)
            if args.agents == "all" or args.purge:
                _uninstall_runtime(plan, manifest, args.purge, remove_profiles=args.agents == "all")
            elif not plan.dry_run:
                _save_manifest(manifest, plan.stamp)
    except (OSError, ValueError) as exc:
        plan.note("uninstall", "removal failed", str(exc), "failed")
    ok = all(step["status"] != "failed" for step in plan.steps)
    if args.json:
        print(json.dumps(dict(ok=ok, dry_run=plan.dry_run, steps=plan.steps), indent=2))
    else:
        plan.summary()
    return 0 if ok else 1
