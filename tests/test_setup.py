"""`qed setup` must be safe: dry-run changes nothing, real runs back up what they replace."""

import hashlib
import io
import json
import os
import shutil
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import helpers
import test_paper
from helpers import ROOT, require_tool
from test_tools import qed
from qed import doctor, net, setup_cmd
from qed.proc import Result


class SetupPlanning(unittest.TestCase):
    def run_setup(self, home: Path, *args):
        env = {"HOME": str(home), "QED_HOME": str(home / ".qed"), "QED_BIN_DIR": str(home / "bin"), "PATH": "/usr/bin:/bin"}
        return qed("setup", "--skip", "lean,python,latex,doctor", *args, env=env)

    def tree(self, home: Path):
        return sorted(str(p.relative_to(home)) for p in home.rglob("*"))

    def test_dry_run_changes_nothing(self):
        with tempfile.TemporaryDirectory() as d:
            home = Path(d)
            (home / ".claude").mkdir()
            before = self.tree(home)
            rc, out, _ = self.run_setup(home, "--dry-run", "--agents", "claude")
            self.assertEqual(rc, 0)
            self.assertIn("dry run", out.lower())
            self.assertIn("qed-research", out)
            self.assertEqual(self.tree(home), before)

    def test_install_is_idempotent_and_backs_up(self):
        with tempfile.TemporaryDirectory() as d:
            home = Path(d)
            old = home / ".claude" / "skills" / "qed-research"
            old.mkdir(parents=True)
            (old / "SKILL.md").write_text("user's own edited copy\n")
            (home / ".codex").mkdir()
            rc, out, err = self.run_setup(home, "--agents", "claude,codex")
            self.assertEqual(rc, 0, out + err)
            for agent in (".claude", ".codex"):
                for skill in ("qed-research", "qed-setup", "qed-paper"):
                    self.assertTrue((home / agent / "skills" / skill / "SKILL.md").exists(), (agent, skill))
            self.assertTrue((home / ".claude/skills/qed-research/references/roles.md").exists())
            backups = list((home / ".qed" / "backups").rglob("SKILL.md"))
            self.assertEqual([b.read_text() for b in backups], ["user's own edited copy\n"])
            self.assertTrue((home / "bin" / "qed").is_symlink())
            rc, out, _ = self.run_setup(home, "--agents", "claude,codex")
            self.assertEqual(rc, 0)
            self.assertNotIn("install skill", out)
            self.assertEqual(len(list((home / ".qed" / "backups").rglob("SKILL.md"))), 1)

    def test_unknown_agent_is_an_error(self):
        with tempfile.TemporaryDirectory() as d:
            rc, out, _ = self.run_setup(Path(d), "--agents", "emacs")
            self.assertEqual(rc, 2)

    def test_only_detected_agents_are_touched_by_default(self):
        with tempfile.TemporaryDirectory() as d:
            home = Path(d)
            (home / ".codex").mkdir()
            env = {"HOME": str(home), "QED_HOME": str(home / ".qed"), "QED_BIN_DIR": str(home / "bin"), "PATH": "/usr/bin:/bin"}
            rc, out, err = qed("setup", "--skip", "lean,python,latex,doctor,cli", env=env)
            self.assertEqual(rc, 0, out + err)
            self.assertTrue((home / ".codex/skills/qed-research/SKILL.md").exists())
            self.assertFalse((home / ".claude").exists())
            self.assertFalse((home / ".cursor").exists())

    def test_json_output_is_valid_json(self):
        with tempfile.TemporaryDirectory() as d:
            home = Path(d)
            (home / ".claude").mkdir()
            for extra in (("--dry-run", "--agents", "claude", "--json"), ("--agents", "claude", "--json")):
                rc, out, err = self.run_setup(home, *extra)
                self.assertEqual(rc, 0, out + err)
                data = json.loads(out)
                self.assertTrue(data["ok"])
                self.assertEqual(data["dry_run"], "--dry-run" in extra)
                self.assertIsInstance(data["steps"], list)

    def test_pdflatex_only_does_not_skip_tectonic(self):
        with tempfile.TemporaryDirectory() as d:
            home = Path(d)
            fakebin = home / "fakebin"
            fakebin.mkdir()
            for tool in ("pdflatex", "latexmk"):
                p = fakebin / tool
                p.write_text("#!/bin/sh\nexit 0\n")
                p.chmod(0o755)
            env = {"HOME": str(home), "QED_HOME": str(home / ".qed"), "QED_BIN_DIR": str(home / "bin"),
                   "PATH": f"{fakebin}:/usr/bin:/bin"}
            rc, out, err = qed("setup", "--dry-run", "--skip", "agents,cli,lean,python,doctor", "--json", env=env)
            self.assertEqual(rc, 0, out + err)
            data = json.loads(out)
            self.assertTrue(any(s["area"] == "latex" and s["action"] == "download tectonic" for s in data["steps"]), data["steps"])


class DoctorAndPackaging(unittest.TestCase):
    def test_doctor_refuses_uncached_mathlib_without_wiping_or_building(self):
        with tempfile.TemporaryDirectory() as d:
            base = Path(d) / "lean-base"
            shutil.copytree(ROOT / "templates" / "lean-project", base)
            mathlib = base / ".lake" / "packages" / "mathlib"
            tactics = mathlib / "Mathlib" / "Tactic"
            tactics.mkdir(parents=True)
            (mathlib / "Mathlib.lean").touch()
            for name in ("Ring", "Linarith"):
                (tactics / f"{name}.lean").touch()
            sentinel = base / ".lake" / "build" / "keep.txt"
            sentinel.parent.mkdir()
            sentinel.write_text("keep")

            lock_path = base / ".lake" / "qed-audit.lock"
            with patch.dict(os.environ, HOME=d, QED_HOME=d, QED_BIN_DIR=str(Path(d) / "bin"), PATH="",
                            QED_LEAN_BASE=str(base), QED_ALLOW_SOURCE_BUILD="0"), \
                 patch.object(doctor, "which", side_effect=lambda tool: tool), \
                 patch.object(doctor, "run", return_value=Result([], 0, "Lean 4", "", 0)) as run, \
                 patch.object(doctor, "file_lock", wraps=doctor.file_lock) as lock:
                checks = {c["id"]: c for c in doctor.collect(quick=False)["checks"]}
            lock.assert_called_once_with(lock_path)
            self.assertTrue(lock_path.exists())
            self.assertEqual(sentinel.read_text(), "keep")
            self.assertFalse(any(call.args[0][:2] == ["lake", "build"] for call in run.call_args_list))
            self.assertNotIn("lean:axiom_audit", checks)
            failed = checks["lean:mathlib_build"]
            self.assertFalse(failed["ok"])
            for name in ("Mathlib.Tactic.Linarith", "Mathlib.Tactic.Ring"):
                self.assertIn(name, failed["detail"])
            self.assertEqual(failed["fix"], "qed cache get Mathlib.Tactic.Linarith Mathlib.Tactic.Ring")

    def test_npm_pack_manifest_includes_assets_and_excludes_pycache(self):
        if not shutil.which("npm"):
            if require_tool("QED_REQUIRE_NPM"):
                self.fail("npm not on PATH, but npm tests are required (QED_REQUIRE_NPM/QED_STRICT_TESTS)")
            self.skipTest("npm not on PATH")
        with tempfile.TemporaryDirectory() as d:
            package = Path(d) / "package"
            package.mkdir()
            for name in ("package.json", ".npmignore", ".gitignore", "README.md", "LICENSE"):
                if (ROOT / name).exists():
                    shutil.copy(ROOT / name, package / name)
            for name in ("bin", "src", "skills", "templates"):
                shutil.copytree(ROOT / name, package / name)
            src = package / "src" / "qed"
            cache = src / "__pycache__"
            cache.mkdir(exist_ok=True)
            (cache / "dummy.pyc").touch()
            (cache / "marker").touch()
            for ext in ("pyc", "pyo", "pyd"):
                (src / f"dummy.{ext}").touch()
            run = subprocess.run(["npm", "pack", "--dry-run", "--json", "--cache", str(Path(d) / "npm-cache")],
                                 cwd=package, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            packed = {f["path"] for f in json.loads(run.stdout)[0]["files"]}
            required = {"bin/qed", "bin/qed.js", "src/qed/cli.py", "src/qed/lean/QedAudit.lean.tmpl",
                        "src/qed/pylib/qed_falsify.py", "templates/lean-project/lakefile.toml", "templates/latex-arxiv/main.tex"}
            required.update(f"skills/qed-{skill}/SKILL.md" for skill in ("research", "setup", "paper"))
            required.update(p.relative_to(ROOT).as_posix() for p in (ROOT / "templates/workspace").rglob(".gitkeep"))
            self.assertEqual(required - packed, set())
            self.assertEqual([p for p in packed if "__pycache__" in Path(p).parts or p.endswith((".pyc", ".pyo", ".pyd"))], [])


class ToolRequirements(unittest.TestCase):
    def test_missing_tools_fail_when_required_and_skip_when_optional(self):
        checks = [
            ("QED_REQUIRE_LEAN", patch.object(helpers, "HAVE_LEAN", False), helpers.LeanCase.setUpClass),
            ("QED_REQUIRE_LATEX", patch.object(test_paper, "which", return_value=None),
             test_paper.PaperGate().test_verified_workspace_builds_pdf_with_generated_audit),
            ("QED_REQUIRE_NPM", patch.object(shutil, "which", return_value=None),
             DoctorAndPackaging().test_npm_pack_manifest_includes_assets_and_excludes_pycache),
        ]
        for flag, missing, check in checks:
            with missing:
                for env in ({}, {flag: "0"}, {flag: "1"}, {"QED_STRICT_TESTS": "1"}):
                    with self.subTest(tool=flag, env=env), patch.dict(os.environ, env, clear=True):
                        if "1" in env.values():
                            with self.assertRaisesRegex(AssertionError, flag):
                                check()
                        else:
                            with self.assertRaises(unittest.SkipTest):
                                check()


class TectonicDownload(unittest.TestCase):
    def test_fetch_sends_headers_with_both_transports(self):
        url = "https://example.org/metadata"
        headers = {"Authorization": "Bearer test-token", "Accept": "application/vnd.github+json"}
        with patch.object(shutil, "which", return_value="curl"), patch.object(subprocess, "run") as run:
            run.return_value = subprocess.CompletedProcess([], 0, stdout=b"[]")
            self.assertEqual(net.fetch(url, headers=headers), b"[]")
            cmd = run.call_args.args[0]
            self.assertEqual([cmd[i + 1] for i, arg in enumerate(cmd) if arg == "-H"],
                             [f"{k}: {v}" for k, v in headers.items()])
        with patch.object(shutil, "which", return_value=None), patch("urllib.request.urlopen") as urlopen:
            urlopen.return_value = io.BytesIO(b"[]")
            self.assertEqual(net.fetch(url, headers=headers), b"[]")
            request = urlopen.call_args.args[0]
            for key, value in headers.items():
                self.assertEqual(request.get_header(key), value)

    def test_pinned_assets_and_verified_extraction(self):
        self.assertEqual(setup_cmd.TECTONIC_VERSION, "0.17.0")
        self.assertEqual({k: digest for k, (_, digest) in setup_cmd.TECTONIC_ASSETS.items()}, {
            ("Darwin", "aarch64"): "a3f1cac7c5678f01661a92212f58480ae3b0634115d880dbc59e2953ded45667",
            ("Darwin", "x86_64"): "7c90ef5b6ddb1eb1937e4337add5237b79338e4b9676459fa91187d24d6cdf80",
            ("Linux", "aarch64"): "b10954a95404f3ab2328d2fa59a5ebab8e657f893fab096f98be8db7c0c979b8",
            ("Linux", "x86_64"): "8533d07f9ccbd7a65824b9e0459041bca34af1eb33daba48f59215593753a3b7",
        })
        archive = io.BytesIO()
        payload = b"test binary"
        with tarfile.open(fileobj=archive, mode="w:gz") as tf:
            member = tarfile.TarInfo("../tectonic")
            member.size = len(payload)
            tf.addfile(member, io.BytesIO(payload))
        data = archive.getvalue()
        for key, (url, digest) in setup_cmd.TECTONIC_ASSETS.items():
            with self.subTest(key=key), tempfile.TemporaryDirectory() as d, \
                 patch.dict(os.environ, {"QED_HOME": d, "HOME": d, "QED_BIN_DIR": d, "PATH": ""}, clear=True), \
                 patch.object(setup_cmd.platform, "system", return_value=key[0]), \
                 patch.object(setup_cmd.platform, "machine", return_value=key[1]), \
                 patch.object(net, "fetch", return_value=data) as fetch:
                self.assertIn("/tectonic%400.17.0/tectonic-0.17.0-" + key[1], url)
                plan = setup_cmd.Plan(False, quiet=True)
                self.assertFalse(setup_cmd.setup_latex(plan, {}))
                self.assertIn("SHA-256", plan.steps[-1]["detail"])
                self.assertEqual(list(Path(d).iterdir()), [])
                with patch.dict(setup_cmd.TECTONIC_ASSETS, {key: (url, hashlib.sha256(data).hexdigest())}):
                    rc, report = helpers.cli_json("setup", "--skip", "agents,cli,lean,python,doctor")
                    self.assertEqual(rc, 0, report)
                self.assertEqual(fetch.call_count, 2)
                fetch.assert_called_with(url, timeout=600)
                binary = Path(d) / "bin/tectonic"
                self.assertEqual(binary.read_bytes(), payload)
                self.assertEqual(binary.stat().st_mode & 0o777, 0o755)
                self.assertFalse((Path(d) / "tectonic").exists())
                self.assertEqual(json.loads((Path(d) / "install.json").read_text())["tectonic"], str(binary))
                rc, report = helpers.cli_json("uninstall")
                self.assertEqual(rc, 0, report)
                self.assertFalse(binary.exists())


if __name__ == "__main__":
    unittest.main()
