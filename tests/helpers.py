"""Shared helpers: build throw-away copies of the fixture project and audit them."""

from __future__ import annotations

import contextlib
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from qed import audit, cli  # noqa: E402
from qed.proc import Result, which  # noqa: E402

FIXTURE = ROOT / "tests" / "fixtures" / "base"
HAVE_LEAN = bool(which("lake"))
TARGET = "Fixture.main"


def require_tool(env_var: str) -> bool:
    return os.environ.get("QED_STRICT_TESTS") == "1" or os.environ.get(env_var) == "1"


def cli_json(*args):
    with contextlib.redirect_stdout(io.StringIO()) as output:
        rc = cli.main([*args, "--json"])
    return rc, json.loads(output.getvalue())


def mock_replay(outcomes):
    """Replace only leanchecker runs. Unspecified modules replay successfully."""
    real_run = audit.run

    def run(cmd, **kwargs):
        if cmd[:3] != ["lake", "env", "leanchecker"]:
            return real_run(cmd, **kwargs)
        result = {"rc": 0, "err": "", **outcomes.get(cmd[-1], {})}
        return Result(cmd, out="", seconds=0, **result)

    return patch.object(audit, "run", side_effect=run)


class LeanCase(unittest.TestCase):
    """Each test gets a fresh project whose honest statement has already been locked."""

    @classmethod
    def setUpClass(cls):
        if not HAVE_LEAN:
            if require_tool("QED_REQUIRE_LEAN"):
                raise AssertionError("lake not found, but Lean tests are required (QED_REQUIRE_LEAN/QED_STRICT_TESTS)")
            raise unittest.SkipTest("lake not found (run `qed setup`)")
        cls.tmp = Path(tempfile.mkdtemp(prefix="qed-test-"))
        cls.locked = cls.tmp / "locked"
        shutil.copytree(FIXTURE, cls.locked, ignore=shutil.ignore_patterns(".lake", "qed-lock.json", "lake-manifest.json"))
        rc, result = cli_json("lock", "--project", str(cls.locked), "-t", TARGET, "--timeout", "600")
        assert rc == 0, result

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def project(self, files: dict | None = None, delete: tuple = ()) -> Path:
        """Copy the locked project (lock file included) and overwrite some files."""
        dst = Path(tempfile.mkdtemp(prefix="case-", dir=self.tmp))
        shutil.rmtree(dst)
        shutil.copytree(self.locked, dst)
        for rel, text in (files or {}).items():
            (dst / rel).parent.mkdir(parents=True, exist_ok=True)
            (dst / rel).write_text(text)
        for rel in delete:
            (dst / rel).unlink()
        return dst

    def audit(self, files=None, targets=(TARGET,), **kw) -> dict:
        return audit.audit_project(self.project(files), list(targets), timeout=600, **kw)

    def failed(self, report: dict) -> set:
        return {c["id"] for c in report["checks"] if c["status"] == "fail"}

    def assertRejected(self, report: dict, *checks: str):
        self.assertFalse(report["ok"], "audit ACCEPTED a cheating project")
        self.assertEqual(report["verdict"], "REJECTED")
        for c in checks:
            self.assertIn(c, self.failed(report), f"expected check {c} to fail; failed: {self.failed(report)}")


MAIN_HEADER = "import Fixture.Defs\n\nnamespace Fixture\n\ntheorem sumTo_succ (n : Nat) : sumTo (n + 1) = (n + 1) + sumTo n := rfl\n\n"
HONEST_PROOF = """  unfold IsGauss
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumTo_succ, Nat.mul_add, ih]
    grind
"""


def main_file(statement: str = "theorem main (n : Nat) : IsGauss n", proof: str = HONEST_PROOF, pre: str = "",
              header: str = MAIN_HEADER) -> str:
    return f"{header}{pre}{statement} := by\n{proof}\nend Fixture\n"
