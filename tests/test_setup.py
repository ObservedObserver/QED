"""`qed setup` must be safe: dry-run changes nothing, real runs back up what they replace."""

import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from helpers import ROOT
from test_tools import qed
from qed import doctor
from qed.proc import Result


class SetupPlanning(unittest.TestCase):
    def run_setup(self, home: Path, *args):
        env = {"HOME": str(home), "QED_HOME": str(home / ".qed"), "QED_BIN_DIR": str(home / "bin")}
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
            with patch.dict(os.environ, QED_HOME=d, QED_LEAN_BASE=str(base), QED_ALLOW_SOURCE_BUILD="0"), \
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
            self.assertEqual(failed["fix"], f"cd {base} && lake exe cache get Mathlib.Tactic.Linarith Mathlib.Tactic.Ring")

    @unittest.skipUnless(shutil.which("npm"), "npm not on PATH")
    def test_npm_pack_manifest_includes_assets_and_excludes_pycache(self):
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


if __name__ == "__main__":
    unittest.main()
