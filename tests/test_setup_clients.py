"""Exercise setup from the actual launchers with isolated homes and executable search paths."""

import ast
import contextlib
import fcntl
import io
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

from helpers import ROOT, cli_json, require_tool
from qed import __version__, cache_cmd, cli, harnesses, paths, runtime, setup_cmd
from qed.proc import Result, file_lock

SKIP = ["--skip", "lean,python,latex,doctor"]


class SetupClients(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.home = self.root / "home"
        self.home.mkdir()
        self.qhome = self.home / ".qed"
        self.bin = self.home / "bin"
        self.fallback = self.qhome / "bin/qed"
        self.link = self.bin / "qed"
        self.tools = self.root / "tools"
        self.tools.mkdir()
        self.tools.joinpath("python3").symlink_to(sys.executable)
        for cmd in ("bash", "dirname", "readlink"):
            (self.tools / cmd).symlink_to(shutil.which(cmd))
        self.node = shutil.which("node")
        self.node_required = require_tool("QED_REQUIRE_NPM")
        self.env = dict(HOME=str(self.home), PATH=str(self.tools), QED_HOME=str(self.qhome),
                        QED_BIN_DIR=str(self.bin), PYTHONDONTWRITEBYTECODE="1")
        env = patch.dict(os.environ, self.env, clear=True)
        env.start()
        self.addCleanup(env.stop)

    def package(self, location="_npx/x/node_modules/qed-agents"):
        dest = self.root / location
        dest.mkdir(parents=True)
        for name in runtime.BUNDLE:
            src = ROOT / name
            if src.is_dir():
                shutil.copytree(src, dest / name)
            else:
                shutil.copy2(src, dest / name)
        return dest

    def invoke(self, *argv, rc=0):
        result = subprocess.run(argv, env=os.environ, cwd=self.root, capture_output=True, text=True, timeout=20)
        self.assertEqual(result.returncode, rc, result.stdout + result.stderr)
        return result.stdout

    def setup_cli(self, *args, package=ROOT, agents="none", rc=0):
        return json.loads(self.invoke(package / "bin/qed", "setup", *SKIP, "--agents", agents, "--json", *args, rc=rc))

    def doctor(self, launcher=None):
        report = json.loads(self.invoke(launcher or ROOT / "bin/qed", "doctor", "--quick", "--json", rc=1))
        return {check["id"]: check for check in report["checks"]}

    def write_tool(self, name, body):
        tool = self.tools / name
        tool.write_text(body)
        tool.chmod(0o755)
        return tool

    def require_node(self):
        if not self.node:
            if self.node_required:
                self.fail("node not on PATH, but Node tests are required (QED_REQUIRE_NPM/QED_STRICT_TESTS)")
            self.skipTest("node not on PATH")

    def test_npx_persists_without_node(self):
        self.require_node()
        pkg = self.package()
        bins = pkg.parent / ".bin"
        bins.mkdir()
        (bins / "qed").symlink_to(pkg / "bin/qed.js")
        (self.tools / "node").symlink_to(self.node)
        os.environ["PATH"] = os.pathsep.join((str(bins), str(self.tools)))
        report = json.loads(self.invoke(bins / "qed", "setup", *SKIP, "--agents", "none", "--json"))
        self.assertIn("PATH hint", [step["action"] for step in report["steps"]])
        self.assertNotIn("qed already on PATH", [step["action"] for step in report["steps"]])
        self.assertEqual(self.link.resolve(), self.qhome / "app/bin/qed")
        shutil.rmtree(self.root / "_npx")
        (self.tools / "node").unlink()
        self.assertIsNone(shutil.which("node"))
        self.assertEqual(self.invoke(self.fallback, "--version").strip(), f"qed {__version__}")
        checks = self.doctor(self.fallback)
        self.assertFalse(checks["cli:on_path"]["ok"])
        self.assertEqual(checks["cli:runtime"]["detail"], f"app (qed {__version__})")

    def test_local_dependency_fallback_uses_app(self):
        self.require_node()
        pkg = self.package("project/node_modules/qed-agents")
        bins = pkg.parent / ".bin"
        bins.mkdir()
        (bins / "qed").symlink_to(pkg / "bin/qed.js")
        (self.tools / "node").symlink_to(self.node)
        os.environ["PATH"] = os.pathsep.join((str(bins), str(self.tools)))
        self.invoke(bins / "qed", "setup", *SKIP, "--agents", "none")
        self.assertEqual(self.fallback.resolve(), self.qhome / "app/bin/qed")
        self.assertEqual(self.link.resolve(), self.qhome / "app/bin/qed")

    def test_package_setup_migrates_live_checkout_links(self):
        self.setup_cli()
        for link in (self.link, self.fallback):
            self.assertEqual(link.resolve(), ROOT / "bin/qed")
        self.assertEqual(runtime.read_manifest()["runtime_mode"], "repo")
        pkg = self.package()
        self.setup_cli(package=pkg)
        for link in (self.link, self.fallback):
            self.assertEqual(link.resolve(), paths.app_dir() / "bin/qed")
        manifest = runtime.read_manifest()
        self.assertEqual(manifest["runtime_mode"], "app")
        self.assertEqual(manifest["app_hash"], runtime.bundle_hash(pkg))

    def test_failed_migration_preserves_active_runtime_record(self):
        self.setup_cli()
        manifest = runtime.read_manifest()
        self.fallback.unlink()
        foreign = self.root / "_npx/x/node_modules/another-tool/bin/qed"
        foreign.parent.mkdir(parents=True)
        foreign.touch()
        self.fallback.symlink_to(foreign)
        self.assertFalse(runtime.is_qed_link(self.fallback))
        self.setup_cli(package=self.package(), rc=1)
        self.assertEqual(runtime.read_manifest(), manifest)
        self.assertEqual(self.fallback.resolve(), foreign)

    def test_external_wrapper_removes_stale_link(self):
        self.write_tool("qed", "#!/bin/sh\necho 'qed 0.1.2'\n")
        self.setup_cli()
        self.assertFalse(self.link.is_symlink())
        self.bin.mkdir()
        self.link.symlink_to(self.root / "_npx/stale/node_modules/qed-agents/bin/qed")
        self.setup_cli()
        self.assertFalse(self.link.is_symlink())
        self.assertEqual(self.invoke(self.fallback, "--version").strip(), f"qed {__version__}")

    def test_external_qed_respects_persistent_path_order_and_aliases(self):
        transient = self.root / "project/node_modules/.bin"
        transient.mkdir(parents=True)
        (transient / "qed").symlink_to(ROOT / "bin/qed")
        alias = self.root / "alias"
        alias.symlink_to(transient)
        foreign = self.write_tool("qed", "#!/bin/sh\necho foreign\n")
        wrapper = self.root / "persistent/qed"
        wrapper.parent.mkdir()
        wrapper.symlink_to(ROOT / "bin/qed")
        os.environ["PATH"] = os.pathsep.join(map(str, (alias, self.tools, wrapper.parent)))
        self.assertIsNone(setup_cmd.find_external_qed())
        self.assertEqual(self.doctor()["cli:on_path"]["detail"], f"{foreign} (not QED)")
        foreign.unlink()
        self.assertEqual(setup_cmd.find_external_qed(), str(wrapper))

    def test_empty_path_and_unrelated_symlink_loop(self):
        loop = self.root / "loop"
        loop.symlink_to(loop)
        with patch.dict(os.environ, PATH=os.pathsep.join(map(str, (loop, self.tools)))):
            self.assertEqual(paths.user_which("python3"), str(self.tools / "python3"))
            self.assertTrue(self.setup_cli("--dry-run")["ok"])
        with patch.dict(os.environ, PATH=""), patch.object(shutil, "which") as which:
            self.assertIsNone(paths.user_which("qed"))
            which.assert_not_called()

    def test_foreign_fallback_fails_setup(self):
        self.fallback.parent.mkdir(parents=True)
        self.fallback.write_text("#!/bin/sh\necho foreign\n")
        self.fallback.chmod(0o755)
        report = self.setup_cli(rc=1)
        self.assertFalse(report["ok"])
        self.assertTrue(any(s["status"] == "failed" and str(self.fallback) in s["detail"] for s in report["steps"]))
        self.assertEqual(self.invoke(self.fallback).strip(), "foreign")

    def test_foreign_executable_and_foreign_link_survive(self):
        self.bin.mkdir()
        foreign = self.root / "_npx/a/node_modules/another-tool/bin/qed"
        foreign.parent.mkdir(parents=True)
        foreign.write_text("#!/bin/sh\necho 'another program'\n")
        foreign.chmod(0o755)
        for symlink in (False, True):
            with self.subTest(symlink=symlink):
                if symlink:
                    self.link.symlink_to(foreign)
                else:
                    shutil.copy2(foreign, self.link)
                self.setup_cli()
                self.assertEqual(self.link.read_bytes(), foreign.read_bytes())
                self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
                self.assertEqual(self.link.read_bytes(), foreign.read_bytes())
                self.assertEqual(self.link.is_symlink(), symlink)
                self.link.unlink()

    def test_dangling_npx_link_repair_diagnosis_and_removal(self):
        self.bin.mkdir()
        self.link.symlink_to(self.root / "_npx/missing/node_modules/another-tool/bin/qed")
        self.assertFalse(runtime.is_qed_link(self.link))
        self.link.unlink()
        target = self.root / "_npx/missing/node_modules/qed-agents/bin/qed"
        self.link.symlink_to(target)
        self.assertTrue(runtime.is_qed_link(self.link))
        check = self.doctor()["cli:link"]
        self.assertFalse(check["ok"])
        self.assertIn(str(target), check["detail"])
        self.assertTrue(check["fix"].startswith("npx -y qed-agents@latest setup --yes"))
        self.setup_cli()
        self.assertEqual(self.link.resolve(), ROOT / "bin/qed")
        self.link.unlink()
        self.link.symlink_to(target)
        self.invoke(ROOT / "bin/qed", "uninstall")
        self.assertFalse(self.link.is_symlink())

    def test_app_idempotency_and_manifest(self):
        pkg = self.package()
        (pkg / "bin/qed.js").chmod(0o644)
        self.setup_cli(package=pkg, agents="claude")
        app = self.qhome / "app"
        before = app.stat().st_mtime_ns
        self.assertEqual((app / "bin/qed.js").stat().st_mode & 0o777, 0o755)
        os.utime(paths.install_manifest(), (1000, 1000))
        report = self.setup_cli(package=pkg, agents="claude")
        self.assertFalse([s for s in report["steps"] if s["status"] == "done"])
        self.assertFalse((self.qhome / "backups").exists())
        self.assertEqual(before, app.stat().st_mtime_ns)
        self.assertEqual(paths.install_manifest().stat().st_mtime, 1000)
        manifest = runtime.read_manifest()
        self.assertEqual((manifest["schema_version"], manifest["runtime_mode"], manifest["version"]), (1, "app", __version__))
        self.assertEqual(manifest["app_hash"], runtime.bundle_hash(pkg))
        for dest, record in manifest["skills"].items():
            self.assertEqual(record["hash"], runtime.tree_hash(Path(dest)))

    def test_dry_run_keeps_home_empty(self):
        self.setup_cli("--dry-run", package=self.package(), agents="all")
        self.assertEqual(list(self.home.iterdir()), [])

    def test_repeat_setup_repairs_launcher_permissions(self):
        pkg = self.package()
        self.setup_cli(package=pkg)
        app = paths.app_dir()
        for source, name in ((pkg, "qed"), (app, "qed.js")):
            with self.subTest(source=source):
                launcher = app / "bin" / name
                launcher.chmod(0o644)
                preview = self.setup_cli("--dry-run", package=source)
                self.assertIn("repair launcher permissions", [s["action"] for s in preview["steps"]])
                self.assertFalse(os.access(launcher, os.X_OK))
                report = self.setup_cli(package=source)
                self.assertIn("repair launcher permissions", [s["action"] for s in report["steps"] if s["status"] == "done"])
                self.assertTrue(os.access(launcher, os.X_OK))
                self.assertEqual(self.invoke(self.fallback, "--version").strip(), f"qed {__version__}")

    def test_materialize_creates_missing_app_parent(self):
        with patch.object(paths, "REPO_ROOT", self.package()):
            target = setup_cmd.materialize_app(setup_cmd.Plan(False, True))
        self.assertTrue(target.is_file())

    def test_node_requirement_when_absent(self):
        self.node = None
        self.node_required = False
        with self.assertRaisesRegex(unittest.SkipTest, "node not on PATH"):
            self.require_node()
        self.node_required = True
        with self.assertRaisesRegex(AssertionError, "QED_REQUIRE_NPM"):
            self.require_node()

    def test_concurrent_installers(self):
        pkg = self.package()
        cmd = [pkg / "bin/qed", "setup", *SKIP, "--agents", "all"]
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as first:
            self.invoke(*cmd)
            output = first.communicate(timeout=20)
            self.assertEqual(first.returncode, 0, output)
        self.assertEqual(runtime.bundle_hash(self.qhome / "app"), runtime.bundle_hash(pkg))
        self.assertEqual(list(self.qhome.glob("app.*")), [])
        self.assertEqual(len(runtime.read_manifest()["skills"]), 8 * len(setup_cmd.bundled_skills()))

    def test_downgrade_requires_force(self):
        pkg = self.package()
        self.setup_cli(package=pkg)
        manifest = runtime.read_manifest()
        manifest["version"] = "9.9.9"
        paths.install_manifest().write_text(json.dumps(manifest))
        (pkg / "README.md").write_text("older package")
        report = self.setup_cli(package=pkg, rc=1)
        self.assertIn("npx -y qed-agents@latest setup --yes", report["steps"][0]["detail"])
        self.assertEqual(runtime.read_manifest(), manifest)
        self.assertNotEqual((self.qhome / "app/README.md").read_text(), "older package")
        self.setup_cli("--force", package=pkg)
        self.assertEqual(runtime.read_manifest()["version"], __version__)
        self.assertEqual((self.qhome / "app/README.md").read_text(), "older package")

    def test_doctor_distinguishes_outdated_modified_and_missing(self):
        pkg = self.package()
        self.setup_cli(package=pkg, agents="claude")
        skill = "skills/qed-paper/SKILL.md"
        (pkg / skill).write_text("new release")
        (self.home / ".claude/skills/qed-research/SKILL.md").write_text("local edit")
        (self.home / ".claude/skills/qed-setup/SKILL.md").unlink()
        checks = self.doctor(pkg / "bin/qed")
        self.assertFalse(checks["cli:on_path"]["ok"])
        check = checks["agent:claude"]
        for state, name in (("outdated", "paper"), ("modified", "research"), ("missing", "setup")):
            self.assertIn(f"{state} {self.home}/.claude/skills/qed-{name}", check["detail"])
        self.assertEqual(check["fix"], f"{self.fallback} setup --yes --skip lean,python,latex")

    def test_harness_detection_and_backup_locations(self):
        gemini = self.home / ".gemini"
        gemini.mkdir()
        self.assertFalse(harnesses.detect_harnesses())
        (gemini / "settings.json").touch()
        self.assertEqual(list(harnesses.detect_harnesses()), ["gemini"])
        (gemini / "settings.json").unlink()
        (gemini / "config").mkdir()
        self.assertEqual(list(harnesses.detect_harnesses()), ["antigravity"])
        self.setup_cli(agents="auto")
        self.assertFalse((gemini / "antigravity").exists())
        for folder in ("config", "antigravity"):
            dest = gemini / folder / "skills/qed-paper"
            dest.mkdir(parents=True, exist_ok=True)
            (dest / "SKILL.md").write_text(folder)
        report = self.setup_cli(agents="all")
        self.assertEqual(set(report["agents"]), {"antigravity"})
        self.assertEqual({p.read_text() for p in (self.qhome / "backups").rglob("SKILL.md")}, {"config", "antigravity"})
        locations = {"claude": ".claude", "codex": ".codex", "antigravity": ".gemini/config", "cursor": ".cursor",
                     "gemini": ".gemini", "opencode": ".config/opencode", "copilot": ".copilot", "agents": ".agents"}
        detected = harnesses.detect_harnesses()
        self.assertEqual(set(detected), set(locations))
        for name, folder in locations.items():
            directory = self.home / folder / "skills"
            self.assertEqual(detected[name]["skills_dir"], str(directory))
            self.assertTrue((directory / "qed-paper/SKILL.md").is_file())
            self.assertTrue(harnesses.HARNESSES[name].doc_url.startswith("https://"))
        self.assertEqual(len(detected["antigravity"]["skills_dirs"]), 2)
        backup_root = self.qhome / "backups/repeat"
        backup = harnesses.unique_backup_path(backup_root, dest)
        backup.mkdir(parents=True)
        self.assertEqual(harnesses.unique_backup_path(backup_root, dest).name, "qed-paper-2")

    def test_uninstall_from_app_and_purge_ownership(self):
        pkg = self.package()
        self.setup_cli(package=pkg, agents="claude")
        (self.home / ".claude/skills/qed-paper/SKILL.md").write_text("my local edit")
        foreign = self.home / ".codex/skills/qed-setup"
        foreign.mkdir(parents=True)
        (foreign / "SKILL.md").write_text("unrelated")
        base = paths.lean_base()
        base.mkdir()
        (self.qhome / "keep.txt").touch()
        elan = self.home / ".elan"
        elan.mkdir()
        (elan / "keep").touch()
        self.invoke(self.qhome / "app/bin/qed", "uninstall", "--dry-run")
        self.assertFalse((self.qhome / "backups").exists())
        msg = self.invoke(self.qhome / "app/bin/qed", "uninstall")
        self.assertIn("--purge", msg)
        self.assertFalse((self.qhome / "app").exists())
        self.assertEqual([p.read_text() for p in (self.qhome / "backups").rglob("SKILL.md")], ["my local edit"])
        self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
        self.assertTrue(base.is_dir())
        (base / ".qed-managed").touch()
        self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
        self.assertEqual([p.name for p in self.qhome.iterdir()], ["keep.txt"])
        self.assertTrue((elan / "keep").is_file())
        self.assertEqual((foreign / "SKILL.md").read_text(), "unrelated")

    def test_shared_local_bin_preserves_unowned_tools(self):
        prefix = self.home / ".local"
        os.environ.update(QED_HOME=str(prefix), QED_BIN_DIR=str(prefix / "bin"))
        paths.tools_bin().mkdir(parents=True)
        for name in ("my-existing-tool", "tectonic"):
            (paths.tools_bin() / name).write_text(name)
        self.setup_cli()
        self.invoke(ROOT / "bin/qed", "uninstall")
        self.assertFalse((paths.tools_bin() / "qed").is_symlink())
        for name in ("my-existing-tool", "tectonic"):
            self.assertEqual((paths.tools_bin() / name).read_text(), name)

    def test_failed_setup_cannot_adopt_existing_lean_project(self):
        base = self.root / "family"
        os.environ.update(QED_LEAN_BASE=str(base), QED_SKIP_DISK_CHECK="1")
        base.mkdir()
        (base / "lakefile.toml").touch()
        proof = base / "FamilyProof.lean"
        proof.write_text("theorem family : True := trivial\n")
        self.write_tool("lake", "#!/bin/sh\nexit 1\n")
        self.invoke(ROOT / "bin/qed", "setup", "--skip", "agents,cli,python,latex,doctor", rc=1)
        self.assertFalse((base / ".qed-managed").exists())
        self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
        self.assertEqual(proof.read_text(), "theorem family : True := trivial\n")

    def test_shared_home_keeps_foreign_app_venv_cache_and_backups(self):
        prefix = self.home / ".local"
        os.environ["QED_HOME"] = str(prefix)
        foreign = ("app/mytool", "venv/pyvenv.cfg", "cache/other.dat", "backups/family/data",
                   "backups/20261129-235959/data", "cache/decl-index-dir.jsonl/keep")
        cache_files = ("cache/decl-index-rev.jsonl", "cache/decl-index-rev.jsonl.tmp", "cache/.index.lock")
        backups = ("backups/20261130-123456/data", "backups/uninstall-20261130-123456/data")
        for name in (*foreign, *cache_files, *backups):
            dest = prefix / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(name)
        for name in backups:
            (prefix / name).parent.joinpath(".qed-managed").touch()
        self.setup_cli()
        for args in ([], ["--purge"]):
            self.invoke(ROOT / "bin/qed", "uninstall", *args)
            for name in foreign:
                self.assertEqual((prefix / name).read_text(), name)
            for name in cache_files:
                self.assertFalse((prefix / name).exists())
            for name in backups:
                self.assertEqual((prefix / name).exists(), not args)
        self.setup_cli(package=self.package(), rc=1)
        self.assertEqual((prefix / "app/mytool").read_text(), "app/mytool")

    def test_setup_marks_only_new_venv_for_uninstall(self):
        os.environ["QED_HOME"] = str(self.home / ".local")
        venv = paths.venv_dir()
        for existing in (False, True):
            with self.subTest(existing=existing):
                if existing:
                    venv.mkdir(parents=True)
                with patch.object(setup_cmd, "run", return_value=Result([], 0, "", "", 0)):
                    self.assertTrue(setup_cmd.setup_python(setup_cmd.Plan(False, True)))
                self.assertEqual((venv / ".qed-managed").is_file(), not existing)
                self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
                self.assertEqual(venv.exists(), existing)

    def test_init_workspace_survives_failed_setup_and_purge(self):
        project = self.root / "research"
        self.invoke(ROOT / "bin/qed", "init", project)
        base = project / ".math-research/lean"
        proof = base / "Research.lean"
        content = proof.read_bytes() + b"\ntheorem original : True := trivial\n"
        proof.write_bytes(content)
        os.environ.update(QED_LEAN_BASE=str(base), QED_SKIP_DISK_CHECK="1")
        self.write_tool("lake", "#!/bin/sh\nexit 1\n")
        self.invoke(ROOT / "bin/qed", "setup", "--skip", "agents,cli,python,latex,doctor", rc=1)
        self.assertFalse((base / ".qed-managed").exists())
        self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
        self.assertEqual(proof.read_bytes(), content)
        self.assertTrue((base / "lakefile.toml").is_file())

    def test_legacy_base_requires_both_original_modules(self):
        base = paths.lean_base()
        shutil.copytree(ROOT / "templates/lean-project", base)
        for name in ("Research.lean", "Research/Basic.lean"):
            with self.subTest(name=name):
                module = base / name
                original = module.read_bytes()
                module.unlink()
                self.assertFalse(setup_cmd._managed_base(base))
                module.write_bytes(original + b"-- local proof\n")
                self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
                self.assertEqual(module.read_bytes(), original + b"-- local proof\n")
                module.write_bytes(original)
        (base.parent / "problem.md").touch()
        self.assertFalse(setup_cmd._managed_base(base))

    def test_lean_base_created_by_setup_is_marked(self):
        os.environ["QED_SKIP_DISK_CHECK"] = "1"
        self.write_tool("lake", "#!/bin/sh\nexit 0\n")
        self.invoke(ROOT / "bin/qed", "setup", "--skip", "agents,cli,python,latex,doctor")
        self.assertTrue((paths.lean_base() / ".qed-managed").is_file())

    def test_legacy_base_with_extra_proofs_survives_purge(self):
        base = paths.lean_base()
        shutil.copytree(ROOT / "templates/lean-project", base)
        for relative in ("FamilyProof.lean", "Research/nested/FamilyProof.lean", "Other/FamilyProof.lean"):
            with self.subTest(relative=relative):
                proof = base / relative
                proof.parent.mkdir(parents=True, exist_ok=True)
                proof.touch()
                self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
                self.assertTrue(proof.exists())
                proof.unlink()
        self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
        self.assertFalse(base.exists())

    def test_purge_waits_for_lean_base_lock(self):
        self.setup_cli(agents="claude")
        skill = self.home / ".claude/skills/qed-setup"
        base = paths.lean_base()
        base.mkdir()
        (base / ".qed-managed").touch()
        lock = base / ".lake/qed-audit.lock"
        with file_lock(lock):
            proc = subprocess.Popen([ROOT / "bin/qed", "uninstall", "--purge", "--json"], stdout=subprocess.PIPE)
            try:
                deadline = time.monotonic() + 5
                while skill.exists() and time.monotonic() < deadline:
                    time.sleep(.02)
                self.assertFalse(skill.exists())
                with self.assertRaises(subprocess.TimeoutExpired):
                    proc.wait(timeout=.25)
                self.assertTrue(lock.is_file())
            except BaseException:
                proc.kill()
                proc.communicate()
                raise
        with proc:
            out, _ = proc.communicate(timeout=5)
            self.assertEqual(proc.returncode, 0, out)
        self.assertFalse(base.exists())

    def test_selective_uninstall_preserves_other_skills_and_runtime(self):
        self.setup_cli(package=self.package(), agents="claude,codex")
        paths.venv_dir().mkdir()
        original = runtime.read_manifest()
        codex_records = {p: r for p, r in original["skills"].items() if r["harness"] == "codex"}
        edited = self.home / ".codex/skills/qed-paper/SKILL.md"
        edited.write_text("local edits")
        shutil.rmtree(self.home / ".claude/skills/qed-setup")
        for agent, records in (("claude", codex_records), ("codex", {})):
            self.invoke(self.fallback, "uninstall", "--agents", agent)
            self.assertEqual(runtime.read_manifest()["skills"], records)
            self.assertTrue(paths.venv_dir().exists())
            self.assertTrue(self.link.exists())
            self.assertTrue(paths.app_dir().exists())
            self.assertFalse((self.home / f".{agent}/skills/qed-paper").exists())
        self.assertEqual([p.read_text() for p in (self.qhome / "backups").rglob("SKILL.md")], ["local edits"])

    def test_selective_purge_retains_only_remaining_skill_ownership(self):
        os.environ["QED_HOME"] = str(self.home / ".local")
        self.setup_cli(agents="claude,codex")
        manifest = runtime.read_manifest()
        binary = paths.tools_bin() / "tectonic"
        binary.touch()
        manifest["tectonic"] = str(binary)
        paths.install_manifest().write_text(json.dumps(manifest))
        self.invoke(ROOT / "bin/qed", "uninstall", "--agents", "claude", "--purge")
        remaining = runtime.read_manifest()
        self.assertEqual({r["harness"] for r in remaining["skills"].values()}, {"codex"})
        self.assertNotIn("tectonic", remaining)
        self.assertFalse(binary.exists())
        binary.parent.mkdir(exist_ok=True)
        binary.write_text("user-installed")
        self.invoke(ROOT / "bin/qed", "uninstall")
        self.assertEqual(binary.read_text(), "user-installed")

    def test_selective_uninstall_of_symlinked_skills(self):
        shared = self.home / ".agents/skills"
        shared.mkdir(parents=True)
        (self.home / ".codex").mkdir()
        (self.home / ".codex/skills").symlink_to(shared)
        self.setup_cli(agents="codex,agents")
        records = runtime.read_manifest()["skills"]
        remaining = {k: r for k, r in records.items() if r["harness"] == "agents"}
        self.assertEqual(len(records), 2 * len(setup_cmd.bundled_skills()))
        report = json.loads(self.invoke(ROOT / "bin/qed", "uninstall", "--agents", "codex", "--json"))
        self.assertIn("shared skill kept for other harness", [s["action"] for s in report["steps"]])
        self.assertEqual(runtime.read_manifest()["skills"], remaining)
        for dest, record in remaining.items():
            self.assertEqual(runtime.tree_hash(Path(dest)), record["hash"])
        self.invoke(ROOT / "bin/qed", "uninstall", "--agents", "agents")
        self.assertEqual(runtime.read_manifest()["skills"], {})
        self.assertEqual(list(shared.iterdir()), [])

    def test_quick_cache_status_scope_and_search(self):
        os.environ["QED_SKIP_DISK_CHECK"] = "1"
        plan = json.loads(self.invoke(ROOT / "bin/qed", "setup", "--dry-run", "--json"))
        self.assertIn("lake exe cache get Mathlib.Tactic", [s["detail"] for s in plan["steps"]])
        self.invoke(ROOT / "bin/qed", "setup", "--profile", "full", "--mathlib-modules", "Mathlib", rc=2)
        self.invoke(ROOT / "bin/qed", "cache", "get", "--all", rc=2)
        base = paths.lean_base()
        shutil.copytree(ROOT / "templates/lean-project", base)
        pkg = base / ".lake/packages/mathlib"
        pkg.mkdir(parents=True)
        (pkg / "Example.olean").touch()
        (base / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "1234"}]}))
        self.write_tool("lake", "#!/bin/sh\nprintf 'downloading\\rcomplete\\n'\n")
        def cache(*args, rc=0):
            return json.loads(self.invoke(ROOT / "bin/qed", "cache", *args, "--json", rc=rc))
        for invalid in ([], ["Bad/Name"], ["x;echo"]):
            self.assertFalse(cache("get", *invalid, rc=2)["ok"])
        cache("get", "Mathlib.Tactic")
        cache("get", "Mathlib.Order")
        status = cache("status")
        self.assertEqual(status, dict(lean_base=str(base), exists=True, scope=["Mathlib.Order", "Mathlib.Tactic"],
                                     is_full=False, olean_count=1, mathlib_rev="1234",
                                     lean_toolchain=(base / "lean-toolchain").read_text().strip()))
        self.write_tool("lake", "#!/bin/sh\necho 'QED_CHECK_BEGIN Missing'\n")
        for fmt in ([], ["--json"]):
            out = self.invoke(ROOT / "bin/qed", "search", "--check", "Missing", *fmt, rc=1)
            self.assertIn("qed cache get <Module>", out)
            if fmt:
                self.assertTrue(json.loads(out)["partial_scope"])
        cache("get", "--all")
        self.invoke(ROOT / "bin/qed", "setup", "--skip", "agents,cli,python,latex,doctor")
        self.assertFalse((base / ".qed-managed").exists())
        self.assertEqual(cache("status")["scope"], ["Mathlib"])

    def test_live_log_and_process_group_cleanup(self):
        self.check_cache_signals([ROOT / "bin/qed"], (None, signal.SIGINT, signal.SIGTERM))

    def test_node_forwards_signals_to_cache_process_group(self):
        self.require_node()
        self.check_cache_signals([self.node, ROOT / "bin/qed.js"], (signal.SIGTERM, signal.SIGHUP, signal.SIGINT))

    def test_sigterm_stops_elan_downloader(self):
        self.require_node()
        os.environ["QED_SKIP_DISK_CHECK"] = "1"
        (self.tools / "sh").symlink_to("/bin/sh")
        self.write_tool("curl", "#!/bin/sh\necho 'downloader'\n")
        self.check_downloader_cleanup([self.node, ROOT / "bin/qed.js", "setup", "--skip", "agents,cli,python,latex,doctor"])

    def test_sigterm_stops_inherited_stdio_process_group(self):
        os.environ["PYTHONPATH"] = str(ROOT / "src")
        self.check_downloader_cleanup([sys.executable, "-c",
                                      "from qed.proc import stream; raise SystemExit(stream(['/bin/sh', '-c', 'downloader; exit 0']))"])

    def check_downloader_cleanup(self, command):
        self.write_tool("downloader", f"""#!{sys.executable}
import fcntl, time
from pathlib import Path
with open('alive', 'w') as guard:
    fcntl.flock(guard, fcntl.LOCK_EX)
    Path('ready').touch()
    deadline = time.monotonic() + 10
    while not Path('finish').exists() and time.monotonic() < deadline:
        time.sleep(.01)
    Path('completed').touch()
""")
        with subprocess.Popen(command, cwd=self.root, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                deadline = time.monotonic() + 5
                while not (self.root / "ready").exists() and proc.poll() is None and time.monotonic() < deadline:
                    time.sleep(.02)
                self.assertTrue((self.root / "ready").exists())
                proc.terminate()
                out, err = proc.communicate(timeout=4)
                self.assertEqual(proc.returncode, 143, (out, err))
                with (self.root / "alive").open() as guard:
                    fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
                self.assertFalse((self.root / "completed").exists())
            finally:
                (self.root / "finish").touch()

    def check_cache_signals(self, launcher, signals):
        base = paths.lean_base()
        base.mkdir(parents=True)
        (base / "lakefile.toml").touch()
        # The grandchild holds a lock for its lifetime. The test can acquire it only after cleanup.
        grandchild = """import fcntl, time
from pathlib import Path
with open('alive', 'w') as guard:
    fcntl.flock(guard, fcntl.LOCK_EX)
    Path('ready').touch()
    time.sleep(15)
"""
        self.write_tool("lake", f"""#!{sys.executable}
import fcntl, os, subprocess, sys, time
from pathlib import Path
guard = open('lake-alive', 'w')
fcntl.flock(guard, fcntl.LOCK_EX)
p = subprocess.Popen([sys.executable, '-c', {grandchild!r}])
while not Path('ready').exists():
    time.sleep(.01)
os.write(2, b'first\\rsecond\\r')
while not Path('finish').exists():
    time.sleep(.01)
p.terminate()
p.wait()
""")
        log = self.qhome / "mathlib-cache.log"
        scope = base / ".qed-cache-scope"
        for sig in signals:
            with self.subTest(signal=sig):
                for path in (base / "finish", base / "ready", log, scope):
                    path.unlink(missing_ok=True)
                cmd = [*launcher, "cache", "get", "Mathlib.Tactic", "--json"]
                with subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as p:
                    try:
                        deadline = time.monotonic() + 6
                        while not (log.exists() and "second\n" in log.read_text()) and time.monotonic() < deadline:
                            time.sleep(.02)
                        self.assertIn("first\nsecond\n", log.read_text())
                        self.assertIsNone(p.poll())
                        if sig:
                            p.send_signal(sig)
                        else:
                            (base / "finish").touch()
                        out, err = p.communicate(timeout=5)
                    finally:
                        (base / "finish").touch()
                    self.assertEqual(p.returncode, (128 + sig) if sig else 0, err)
                    if sig:
                        self.assertEqual(out, "")
                    else:
                        self.assertTrue(json.loads(out)["ok"])
                self.assertEqual(scope.exists(), sig is None)
                for name in ("lake-alive", "alive"):
                    with (base / name).open() as guard:
                        fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)

    def test_disk_space_first_install_and_full_upgrade(self):
        base = self.root / "new/parent/base"
        os.environ["QED_LEAN_BASE"] = str(base)
        usage = shutil.disk_usage(self.root)._replace(free=1024 ** 3)
        with patch.object(shutil, "disk_usage", return_value=usage) as disk:
            rc, report = cli_json("setup", "--dry-run", "--skip", "agents,cli,python,latex,doctor")
            self.assertEqual(rc, 1)
            self.assertIn("1.00 GiB free, 6.0 GiB needed", report["steps"][-1]["detail"])
            disk.assert_called_once_with(self.root)
            (base / ".lake/packages/mathlib").mkdir(parents=True)
            (base / "lakefile.toml").touch()
            (base / ".qed-cache-scope").write_text("Mathlib.Tactic\n")
            disk.reset_mock()
            self.assertTrue(setup_cmd.setup_lean(setup_cmd.Plan(True, True), ["Mathlib.Tactic"]))
            disk.assert_not_called()
            rc, report = cli_json("cache", "get", "--all")
            self.assertEqual(rc, 1)
            self.assertIn("11.0 GiB needed", report["error"])
            (base / ".qed-cache-scope").write_text("Mathlib\n")
            self.assertTrue(setup_cmd.setup_lean(setup_cmd.Plan(True, True), None))

    def test_launcher_platform_version_signal_and_sudo_guards(self):
        self.require_node()
        self.assertEqual(json.loads((ROOT / "package.json").read_text())["version"], __version__)
        ast.parse((ROOT / "src/qed/__main__.py").read_text(), feature_version=(3, 5))
        hook = self.root / "sitecustomize.py"
        os.environ["PYTHONPATH"] = str(self.root)
        js = ROOT / "bin/qed.js"
        for simulated, message in (("sys.platform = 'win32'", "WSL2"), ("sys.version_info = (3, 8, 7)", "found 3.8.7")):
            hook.write_text("import sys\n" + simulated)
            for launcher in ([ROOT / "bin/qed"], [self.node, js]):
                p = subprocess.run([*launcher, "--version"], capture_output=True, text=True)
                self.assertEqual((p.returncode, p.stdout, len(p.stderr.splitlines())), (2, "", 1))
                self.assertIn(message, p.stderr)
        hook.unlink()
        node_hook = self.root / "win.cjs"
        node_hook.write_text("Object.defineProperty(process, 'platform', {value:'win32'});")
        p = subprocess.run([self.node, "-r", node_hook, js], capture_output=True, text=True)
        self.assertEqual((p.returncode, len(p.stderr.splitlines())), (2, 1))
        self.assertIn("WSL2", p.stderr)
        os.environ["QED_PYTHON"] = str(self.tools / "absent")
        p = subprocess.run([self.node, js], capture_output=True, text=True)
        self.assertEqual(p.returncode, 2)
        self.assertIn("QED_PYTHON", p.stderr)
        self.assertIn("python3 (>= 3.9)", p.stderr)
        for name, rc in (("INT", 130), ("TERM", 143), ("HUP", 129), ("KILL", 1)):
            os.environ["QED_PYTHON"] = str(self.write_tool("signal-python", f"#!/bin/sh\nkill -{name} $$\n"))
            self.invoke(self.node, js, rc=rc)
        with patch.object(os, "geteuid", return_value=0), patch.dict(os.environ, SUDO_USER="alice"), \
             contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(cli.main(["setup", "--dry-run"]), 2)
        self.assertIn("sudo", err.getvalue())
        self.assertFalse(self.qhome.exists())

    def test_missing_linux_venv_support_hint(self):
        with patch.object(setup_cmd, "run", return_value=Result([], 1, "", "No module named venv", 0)):
            plan = setup_cmd.Plan(False, quiet=True)
            self.assertFalse(setup_cmd.setup_python(plan))
        self.assertIn("sudo apt install python3-venv", plan.steps[-1]["detail"])

    def test_json_validation_errors(self):
        for args, message in ((("setup", "--skip", "bogus"), "unknown --skip"),
                              (("setup", "--agents", "bogus"), "unknown agent"),
                              (("uninstall", "--agents", "bogus"), "unknown agent"),
                              (("setup", "--profile", "full", "--mathlib-modules", "Mathlib"), "conflicts")):
            with self.subTest(args=args):
                rc, report = cli_json(*args)
                self.assertEqual(rc, 2)
                self.assertFalse(report["ok"])
                self.assertIn(message, report["error"])
        with patch.object(os, "geteuid", return_value=0), patch.dict(os.environ, SUDO_USER="alice"):
            rc, report = cli_json("setup")
            self.assertEqual(rc, 2)
            self.assertFalse(report["ok"])
            self.assertIn("sudo", report["error"])

    def test_corrupt_install_manifest_does_not_break_commands(self):
        self.qhome.mkdir()
        for contents in ('{"skills":', "[]", "null"):
            with self.subTest(contents=contents):
                paths.install_manifest().write_text(contents)
                self.assertIn("cli:runtime", self.doctor())
                self.assertTrue(json.loads(self.invoke(ROOT / "bin/qed", "uninstall", "--json"))["ok"])

    def test_malformed_skill_records_doctor_setup_and_uninstall(self):
        self.setup_cli(agents="codex,agents")
        records = runtime.read_manifest()["skills"]
        dest = self.home / ".codex/skills/qed-paper"
        valid = {path: record for path, record in records.items() if record["harness"] == "agents"}
        for skills in (None, ["bad"], {**valid, str(dest): None},
                       {**valid, str(dest): {"harness": "codex", "skill": "qed-paper", "hash": []}},
                       {**valid, str(dest): {"skill": "qed-paper"}}):
            with self.subTest(skills=skills):
                dest.mkdir(parents=True, exist_ok=True)
                (dest / "SKILL.md").write_text("user edits")
                paths.install_manifest().write_text(json.dumps({"skills": skills}))
                self.assertIn("modified", self.doctor()["agent:codex"]["detail"])
                self.assertTrue(self.setup_cli("--dry-run", agents="codex")["ok"])
                report = json.loads(self.invoke(ROOT / "bin/qed", "uninstall", "--agents", "codex", "--json"))
                self.assertTrue(report["ok"])
                self.assertEqual((dest / "SKILL.md").read_text(), "user edits")
                self.assertEqual(runtime.read_manifest()["skills"], valid if isinstance(skills, dict) else {})

    def test_cache_json_survives_invalid_manifest_and_log_path(self):
        base = paths.lean_base()
        base.mkdir(parents=True)
        (base / "lakefile.toml").touch()
        (base / "lake-manifest.json").write_text('{"packages":')
        self.assertIsNone(cli_json("cache", "status")[1]["mathlib_rev"])
        (self.qhome / "mathlib-cache.log").mkdir()
        rc, report = cli_json("cache", "get", "Mathlib.Tactic")
        self.assertEqual(rc, 1)
        self.assertFalse(report["ok"])
        self.assertIn("mathlib-cache.log", report["error"])

    def test_upgrade_removes_readonly_previous_app(self):
        pkg = self.package()
        self.setup_cli(package=pkg)
        (paths.app_dir() / "skills").chmod(0o555)
        (pkg / "README.md").write_text("new bundle")
        self.assertTrue(self.setup_cli(package=pkg)["ok"])
        self.assertEqual((paths.app_dir() / "README.md").read_text(), "new bundle")
        self.assertEqual(runtime.read_manifest()["app_hash"], runtime.bundle_hash(pkg))
        self.assertEqual(list(self.qhome.glob("app.old.*")), [])

    def test_upgrade_records_active_app_if_cleanup_fails(self):
        pkg = self.package()
        self.setup_cli(package=pkg)
        (pkg / "README.md").write_text("new bundle")
        def remove(path):
            if path.name.startswith("app.old."):
                raise PermissionError("busy filesystem")
            runtime.remove_path(path)
        with patch.object(paths, "REPO_ROOT", pkg), patch.object(setup_cmd, "remove_path", side_effect=remove):
            rc, report = cli_json("setup", *SKIP, "--agents", "none")
        self.assertEqual(rc, 0)
        self.assertTrue(any(s["status"] == "skipped" and "busy filesystem" in s["detail"] for s in report["steps"]))
        self.assertEqual(runtime.read_manifest()["app_hash"], runtime.bundle_hash(pkg))
        self.setup_cli(package=pkg)
        self.assertEqual(list(self.qhome.glob("app.old.*")), [])

    def test_interrupted_swap_restores_working_app(self):
        pkg = self.package()
        self.setup_cli(package=pkg)
        app = paths.app_dir()
        before = runtime.bundle_hash(app)
        (pkg / "README.md").write_text("new bundle")
        rename = Path.rename

        def fail_stage(path, dest):
            if path.name.startswith("app.staging.") and dest == app:
                raise OSError("interrupted swap")
            return rename(path, dest)

        with patch.object(paths, "REPO_ROOT", pkg), patch.object(Path, "rename", fail_stage):
            with self.assertRaisesRegex(OSError, "interrupted swap"):
                setup_cmd.materialize_app(setup_cmd.Plan(False, True))
        self.assertEqual(runtime.bundle_hash(app), before)
        self.assertEqual(list(self.qhome.glob("app.*")), [])
        self.assertEqual(self.invoke(self.fallback, "--version").strip(), f"qed {__version__}")

    def test_tty_and_non_tty_cache_progress_throttling(self):
        base = paths.lean_base()
        def emit(cmd, **kwargs):
            for line in ("one", "two", "three", "four"):
                kwargs["on_output"](line)
            return Result(cmd, 0, "", "", 11)
        for tty, expected in ((True, ["one", "three", "four"]), (False, ["one", "four"])):
            with self.subTest(tty=tty), contextlib.redirect_stdout(io.StringIO()) as output, \
                 patch.object(output, "isatty", return_value=tty), patch.object(cache_cmd, "run", side_effect=emit), \
                 patch.object(time, "monotonic", side_effect=[0, 0, .1, .3, 11]):
                log = self.root / f"cache-{tty}.log"
                cache_cmd.download_mathlib_cache(base, ["Mathlib.Tactic"], quiet=False, log_path=log)
                display = output.getvalue()
                self.assertEqual([s for s in ("one", "two", "three", "four") if s in display], expected)
                self.assertEqual("\r" in display, tty)
                self.assertTrue(display.endswith("\n"))
                self.assertIn("Cache downloaded", display)
                self.assertEqual(log.read_text().splitlines(), ["one", "two", "three", "four"])

    def test_purge_preserves_preexisting_dated_backup_in_shared_home(self):
        os.environ["QED_HOME"] = str(self.home / ".local")
        dated = paths.qed_home() / "backups/20261129-235959"
        dated.mkdir(parents=True)
        (dated / "keep.txt").write_text("personal backup")
        old_skill = self.home / ".claude/skills/qed-paper"
        old_skill.mkdir(parents=True)
        (old_skill / "SKILL.md").write_text("previous skill")
        self.setup_cli(agents="claude")
        self.invoke(ROOT / "bin/qed", "uninstall", "--purge")
        self.assertEqual((dated / "keep.txt").read_text(), "personal backup")
        self.assertEqual(list((paths.qed_home() / "backups").rglob("SKILL.md")), [])

    def test_materialize_preserves_foreign_staging_and_old_dirs(self):
        os.environ["QED_HOME"] = str(self.home / ".local")
        for name in ("app.old.43", "app.staging.42"):
            foreign = paths.qed_home() / name
            foreign.mkdir(parents=True)
            (foreign / "keep.txt").write_text(name)
        pkg = self.package()
        self.assertTrue(self.setup_cli(package=pkg)["ok"])
        for name in ("app.old.43", "app.staging.42"):
            self.assertEqual((paths.qed_home() / name / "keep.txt").read_text(), name)

    def test_failed_fallback_during_migration_leaves_public_link_untouched(self):
        self.setup_cli(agents="none")
        repo_target = self.link.resolve()
        before_manifest = paths.install_manifest().read_text()
        self.fallback.unlink()
        self.fallback.write_text("#!/bin/sh\necho other-app\n")
        self.fallback.chmod(0o755)
        report = self.setup_cli(package=self.package(), agents="none", rc=1)
        self.assertFalse(report["ok"])
        self.assertEqual(self.link.resolve(), repo_target)
        self.assertEqual(paths.install_manifest().read_text(), before_manifest)
        self.assertFalse(paths.app_dir().exists())

    def test_repeat_setup_repairs_missing_app_launcher(self):
        pkg = self.package()
        for qhome in (self.qhome, self.home / ".local"):
            with self.subTest(qhome=qhome.name):
                os.environ["QED_HOME"] = str(qhome)
                self.setup_cli(package=pkg, agents="none")
                (paths.app_dir() / "bin/qed").unlink()
                self.assertTrue(self.setup_cli(package=pkg, agents="none")["ok"])
                self.assertEqual(self.invoke(paths.tools_bin() / "qed", "--version").strip(), f"qed {__version__}")
                self.assertEqual(self.invoke(self.link, "--version").strip(), f"qed {__version__}")

    def test_same_second_backup_collision_preserves_preexisting_dir(self):
        os.environ["QED_HOME"] = str(self.home / ".local")
        with patch.object(setup_cmd.time, "strftime", return_value="20261130-035113"):
            existing = paths.qed_home() / "backups/20261130-035113"
            existing.mkdir(parents=True)
            (existing / "keep.txt").write_text("personal")
            old_skill = self.home / ".claude/skills/qed-paper"
            old_skill.mkdir(parents=True)
            (old_skill / "SKILL.md").write_text("old")
            rc, report = cli_json("setup", "--skip", "cli,lean,python,latex,doctor", "--agents", "claude")
            self.assertEqual(rc, 0, report)
            self.assertFalse((existing / ".qed-managed").exists())
            rc, urep = cli_json("uninstall", "--purge")
            self.assertEqual(rc, 0, urep)
            self.assertEqual((existing / "keep.txt").read_text(), "personal")
            self.assertEqual(list((paths.qed_home() / "backups").rglob("SKILL.md")), [])

    def test_pid_collision_with_foreign_app_old_dir_is_preserved(self):
        os.environ["QED_HOME"] = str(self.home / ".local")
        foreign_old = paths.qed_home() / f"app.old.{os.getpid()}"
        foreign_old.mkdir(parents=True)
        (foreign_old / "keep.txt").write_text("not qed")
        pkg = self.package()
        with patch.object(paths, "REPO_ROOT", pkg):
            rc, report = cli_json("setup", "--skip", "agents,lean,python,latex,doctor")
        self.assertEqual(rc, 0, report)
        self.assertEqual((foreign_old / "keep.txt").read_text(), "not qed")
