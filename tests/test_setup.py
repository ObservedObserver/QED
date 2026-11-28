"""`qed setup` must be safe: dry-run changes nothing, real runs back up what they replace."""

import json
import tempfile
import unittest
from pathlib import Path

from test_tools import qed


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


if __name__ == "__main__":
    unittest.main()
