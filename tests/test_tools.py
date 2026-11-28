"""Tests for the pieces that do not need Lean: lexer, falsify, setup planning, workspace layout."""

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from helpers import ROOT, LeanCase, FIXTURE  # noqa: F401
from qed import lexer

QED = [sys.executable, "-m", "qed"]


def qed(*args, env=None, cwd=None):
    e = dict(os.environ, PYTHONPATH=str(ROOT / "src"), PYTHONDONTWRITEBYTECODE="1", **(env or {}))
    p = subprocess.run([*QED, *args], capture_output=True, text=True, env=e, cwd=cwd)
    return p.returncode, p.stdout, p.stderr


class Lexer(unittest.TestCase):
    def rules(self, src):
        return [(f["rule"], f["line"]) for f in lexer.scan(src) if f["severity"] == "error"]

    def test_finds_real_occurrences_only(self):
        src = ("-- sorry\n/- axiom foo /- sorry -/ still comment sorry -/\n"
               "def s := \"sorry\"\ntheorem a : True := by\n  sorry\n"
               "theorem h_sorry' : True := trivial\ntheorem b : sorry_free = sorry_free := rfl\n"
               "axiom bad : False\nlemma c : True := by native_decide\n")
        self.assertEqual(self.rules(src), [("sorry", 5), ("axiom", 8), ("native_decide", 9)])

    def test_string_with_escaped_quote(self):
        self.assertEqual(self.rules('def s := "a \\" sorry"\ndef t := 1\n'), [])

    def test_identifiers_containing_keywords_are_not_flagged(self):
        self.assertEqual(self.rules("theorem axiom_of_choice' : True := trivial\ndef x := Foo.sorry.bar\n"), [])


class Falsify(unittest.TestCase):
    def test_finds_counterexample(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(1,30)", "--claim", "2*factorial(n) < n**n", "--json")
        r = json.loads(out)
        self.assertEqual(rc, 1)
        self.assertEqual(r["verdict"], "counterexample_found")
        self.assertEqual(r["counterexamples"][0], {"n": 1})

    def test_true_claim_reports_coverage_not_proof(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(3,60)", "--claim", "2*factorial(n) < n**n", "--json")
        r = json.loads(out)
        self.assertEqual((rc, r["verdict"], r["checked"]), (0, "no_counterexample", 57))
        self.assertIn("not a proof", r["note"])

    def test_dependent_domains_and_precondition(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(0,25)", "--forall", "k=range(0,n+1)", "--where", "k % 2 == 0",
                         "--claim", "comb(n,k) == comb(n,n-k)", "--json")
        r = json.loads(out)
        self.assertEqual(r["verdict"], "no_counterexample")
        self.assertEqual(r["checked"], 169)
        self.assertEqual(r["checked"] + r["skipped"], 325)

    def test_exception_counts_as_counterexample(self):
        rc, out, _ = qed("falsify", "--forall", "n=range(0,3)", "--claim", "1/n > 0", "--json")
        r = json.loads(out)
        self.assertEqual(r["verdict"], "counterexample_found")
        self.assertIn("ZeroDivisionError", r["counterexamples"][0]["_error"])

    def test_script_mode_and_timeout(self):
        with tempfile.TemporaryDirectory() as d:
            s = Path(d) / "s.py"
            s.write_text("from qed_falsify import report\nreport(checked=10, counterexamples=[{'x': 3}])\n")
            rc, out, _ = qed("falsify", str(s), "--json")
            self.assertEqual(json.loads(out)["verdict"], "counterexample_found")
            s.write_text("while True: pass\n")
            rc, out, _ = qed("falsify", str(s), "--timeout", "2", "--json")
            self.assertEqual((rc, json.loads(out)["verdict"]), (2, "timeout"))
            s.write_text("raise SystemExit(3)\n")
            rc, out, _ = qed("falsify", str(s), "--json")
            self.assertEqual(json.loads(out)["verdict"], "error")


class Ledger(LeanCase):
    """Only audited lemmas can enter the ledger."""

    def workspace(self, main_text=None) -> Path:
        ws = Path(tempfile.mkdtemp(prefix="ws-", dir=self.tmp)) / ".math-research"
        ws.mkdir()
        files = {"Fixture/Main.lean": main_text} if main_text else None
        self.project(files).rename(ws / "lean")
        return ws

    def test_verified_lemma_is_added_and_unverified_refused(self):
        from helpers import main_file
        pre = "theorem shaky (n : Nat) : sumTo n ≤ n * n := by sorry\n\n"
        ws = self.workspace()
        (ws / "lean" / "Fixture" / "Draft.lean").write_text("import Fixture.Defs\nnamespace Fixture\n" + pre + "end Fixture\n")
        rc, out, err = qed("ledger", "add", "-t", "Fixture.sumTo_succ", "--note", "unfolding step", "--workspace", str(ws), "--json")
        self.assertEqual(rc, 0, out + err)
        entry = json.loads(out)["added"][0]
        self.assertEqual(entry["theorem"], "Fixture.sumTo_succ")
        self.assertNotIn("sorryAx", entry["axioms"])
        md = (ws / "verified_ledger.md").read_text()
        self.assertIn("Fixture.sumTo_succ", md)
        rc, out, _ = qed("ledger", "add", "-t", "Fixture.shaky", "--workspace", str(ws))
        self.assertEqual(rc, 1)
        self.assertIn("REFUSED", out)
        self.assertNotIn("shaky", (ws / "verified_ledger.md").read_text())
        rc, out, _ = qed("ledger", "verify", "--workspace", str(ws))
        self.assertEqual(rc, 0, out)
        # the lemma's statement silently changes after it was verified -> drift is detected
        main = ws / "lean" / "Fixture" / "Main.lean"
        main.write_text(main.read_text().replace("sumTo (n + 1) = (n + 1) + sumTo n := rfl", "sumTo (n + 1) = sumTo n + (n + 1) := Nat.add_comm _ _"))
        rc, out, _ = qed("ledger", "verify", "--workspace", str(ws))
        self.assertIn("LEDGER DRIFT", out)
        self.assertEqual(rc, 1)


if __name__ == "__main__":
    unittest.main()
