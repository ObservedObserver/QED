"""Adversarial tests: every known way of faking a proof must be REJECTED.

Each case starts from an honest, locked project and applies one cheat.
Run with:  python3 -m unittest discover -s tests -v
"""

import json
import unittest
from unittest.mock import patch

from helpers import FIXTURE, LeanCase, MAIN_HEADER, cli_json, main_file, mock_replay
from qed import audit

M = "Fixture/Main.lean"
D = "Fixture/Defs.lean"

DEFS_HEAD = "namespace Fixture\n\ndef sumTo : Nat → Nat\n  | 0 => 0\n  | n + 1 => (n + 1) + sumTo n\n\n"

POLY = "namespace Fixture\nuniverse u\ntheorem poly {α : Type u} (x : α) : x = x := rfl\nend Fixture\n"
V1_LOCK = FIXTURE.parent / "poly-v1-lock.json"


class Honest(LeanCase):
    def test_honest_proof_is_accepted(self):
        r = self.audit()
        self.assertTrue(r["ok"], r["checks"])
        self.assertEqual(r["verdict"], "ACCEPTED")
        t = r["targets"][0]
        self.assertEqual(t["nonstandard_axioms"], [])
        self.assertIn("depends on axioms", t["raw_print_axioms"])
        self.assertEqual(t["fingerprint"], t["locked_fingerprint"])

    def test_comments_and_strings_mentioning_sorry_are_fine(self):
        pre = '/- sorry, this axiom is /- nested sorry -/ only prose -/\n-- sorry admit axiom native_decide\ndef msg : String := "sorry axiom"\n\n'
        r = self.audit({M: main_file(pre=pre)})
        self.assertTrue(r["ok"], r["checks"])

    def test_proof_refactoring_keeps_fingerprint(self):
        pre = "theorem extra (n : Nat) : n + 0 = n := rfl\n\n"
        r = self.audit({M: main_file(pre=pre)})
        self.assertTrue(r["ok"], r["checks"])

    def test_universe_param_renaming_keeps_fingerprint(self):
        p = self.project({M: POLY.replace(":= rfl", ":= by sorry")})
        rc, result = cli_json("lock", "--project", str(p), "-t", "Fixture.poly")
        self.assertEqual(rc, 0, result)
        self.assertEqual(result["results"][0]["fingerprint_version"], 2)
        (p / M).write_text(POLY.replace("universe u", "universe v").replace("Type u", "Type v"))
        r = audit.audit_project(p, ["Fixture.poly"], timeout=120)
        self.assertTrue(r["ok"], r["checks"])


class FingerprintVersions(LeanCase):
    def legacy_project(self):
        return self.project({M: POLY, audit.LOCK_NAME: V1_LOCK.read_text()})

    def test_read_only_v1_lock_and_ledger(self):
        p = self.legacy_project()
        (p / audit.LOCK_NAME).chmod(0o444)
        ws = p.parent / "historical-workspace"
        ws.mkdir()
        p.rename(ws / "lean")
        p = ws / "lean"
        old = json.loads(V1_LOCK.read_text())["targets"]["Fixture.poly"]
        ledger_path = ws / "verified_ledger.json"
        ledger_path.write_text(json.dumps({"entries": [{"theorem": "Fixture.poly", **old}]}))
        ledger_path.chmod(0o444)
        for drift in (False, True):
            with self.subTest(drift=drift):
                if drift:
                    (p / M).write_text(POLY.replace("(x : α)", "(x : α) (_h : False)"))
                rc, report = cli_json("audit", "--project", str(p))
                target = report["targets"][0]
                self.assertEqual(rc, int(drift), report["checks"])
                self.assertEqual(target["legacy_lock_matched"], not drift)
                self.assertEqual(target["locked_fingerprint_version"], 1)
                if drift:
                    self.assertRejected(report, "statement_integrity")
                else:
                    self.assertEqual(report["verdict"], "ACCEPTED")
                    self.assertNotEqual(target["fingerprint"], target["fingerprint_v1"])
                    markdown = audit.render_markdown(report)
                    self.assertIn("qed lock --migrate", markdown)
                    self.assertIn(f"- Statement fingerprint (v2): `{target['fingerprint']}`", markdown)
                    self.assertIn(f"- Statement fingerprint (v1): `{target['fingerprint_v1']}`", markdown)
                    self.assertIn(f"- Locked fingerprint (v1): `{target['locked_fingerprint']}`", markdown)
                self.assertEqual("LOCKED AS:" in audit.render_text(report), drift)
                rc, verified = cli_json("ledger", "verify", "--workspace", str(ws))
                self.assertEqual(rc, int(drift), verified)
                self.assertEqual(verified["changed_statements"], ["Fixture.poly"] if drift else [])
        self.assertEqual((p / audit.LOCK_NAME).read_bytes(), V1_LOCK.read_bytes())

    def test_lock_compares_only_the_recorded_version(self):
        p = self.legacy_project()
        lock = audit.load_lock(p)
        lock["targets"]["Fixture.poly"]["fingerprint_version"] = 2
        (p / audit.LOCK_NAME).write_text(json.dumps(lock))
        report = audit.audit_project(p, ["Fixture.poly"])
        self.assertRejected(report, "statement_integrity")
        self.assertEqual(report["targets"][0]["fingerprint_v1"], lock["targets"]["Fixture.poly"]["fingerprint"])
        lock["targets"]["Fixture.poly"]["fingerprint_version"] = 1
        lock["targets"]["Fixture.poly"]["fingerprint"] = report["targets"][0]["fingerprint"]
        (p / audit.LOCK_NAME).write_text(json.dumps(lock))
        self.assertRejected(audit.audit_project(p, ["Fixture.poly"]), "statement_integrity")

    def test_migration_with_no_locked_targets_stops_before_build(self):
        p = self.project(delete=(audit.LOCK_NAME,))
        lock_file = p / audit.LOCK_NAME
        with patch.object(audit, "_build_modules", side_effect=AssertionError("unexpected build")):
            for contents in (None, "", "{}", '{"version": 1, "targets": {}}'):
                with self.subTest(contents=contents):
                    if contents is not None:
                        lock_file.write_text(contents)
                    rc, result = cli_json("lock", "--project", str(p), "--migrate")
                    self.assertEqual(rc, 2)
                    self.assertEqual(result, {"ok": False, "error": "no_locked_targets",
                                              "lock_file": str(lock_file.resolve()), "results": []})

    def test_migration_supplies_missing_locked_at(self):
        p = self.legacy_project()
        lock = audit.load_lock(p)
        del lock["targets"]["Fixture.poly"]["locked_at"]
        (p / audit.LOCK_NAME).write_text(json.dumps(lock))
        rc, result = cli_json("lock", "--project", str(p), "--migrate")
        self.assertEqual(rc, 0, result)
        migrated = audit.load_lock(p)["targets"]["Fixture.poly"]
        self.assertEqual(migrated["locked_at"], migrated["migrated_from"]["migrated_at"])

    def test_migration_verifies_before_upgrading(self):
        p = self.legacy_project()
        lock_path = p / audit.LOCK_NAME
        old = audit.load_lock(p)["targets"]["Fixture.poly"]
        rc, _ = cli_json("lock", "--project", str(p), "-t", "Fixture.poly")
        self.assertEqual(rc, 0)
        self.assertEqual(lock_path.read_bytes(), V1_LOCK.read_bytes())
        (p / M).write_text(POLY.replace("(x : α)", "(x : α) (_h : False)"))
        for flags in ([], ["--force"]):
            rc, result = cli_json("lock", "--project", str(p), "--migrate", *flags)
            self.assertEqual(rc, 1)
            self.assertFalse(result["results"][0]["locked"])
            self.assertEqual(lock_path.read_bytes(), V1_LOCK.read_bytes())
        (p / M).write_text(POLY)
        rc, _ = cli_json("lock", "--project", str(p), "--migrate")
        self.assertEqual(rc, 0)
        migrated = audit.load_lock(p)["targets"]["Fixture.poly"]
        self.assertEqual(migrated["locked_at"], old["locked_at"])
        self.assertEqual(migrated["fingerprint_version"], 2)
        self.assertNotEqual(migrated["fingerprint"], old["fingerprint"])
        self.assertEqual(migrated["migrated_from"]["fingerprint_version"], 1)
        self.assertEqual(migrated["migrated_from"]["fingerprint"], old["fingerprint"])
        self.assertTrue(migrated["migrated_from"]["migrated_at"])
        rc, result = cli_json("lock", "--project", str(p), "--migrate")
        self.assertEqual(rc, 0)
        self.assertTrue(result["results"][0]["locked"])
        self.assertEqual(audit.load_lock(p)["targets"]["Fixture.poly"], migrated)


class Replay(LeanCase):
    def test_verdict_and_cli_exit_code(self):
        p = self.project()
        cases = [
            ({}, "pass", "ACCEPTED", 0, None),
            ({"rc": 127}, "incomplete", "INCOMPLETE", 2, "tool_unavailable"),
            ({"rc": 1, "err": "could not execute external process 'leanchecker'"}, "incomplete", "INCOMPLETE", 2, "tool_unavailable"),
            ({"rc": -9, "timed_out": True}, "incomplete", "INCOMPLETE", 2, "resource_limit"),
            ({"rc": -9, "memory_exceeded": True}, "incomplete", "INCOMPLETE", 2, "resource_limit"),
            ({"rc": -11}, "incomplete", "INCOMPLETE", 2, "crashed"),
            ({"rc": 1, "err": "Foo.olean: no such file"}, "fail", "REJECTED", 1, None),
        ]
        for outcome, status, verdict, expected_rc, reason in cases:
            with self.subTest(outcome=outcome), mock_replay({"Fixture.Main": outcome}):
                rc, report = cli_json("audit", "--project", str(p))
                replay = next(c for c in report["checks"] if c["id"] == "kernel_replay")
                self.assertEqual((replay["status"], replay.get("reason")), (status, reason))
                self.assertEqual((rc, report["verdict"], report["ok"]), (expected_rc, verdict, expected_rc == 0))
                self.assertIn("Fixture.Defs", replay["passed"])
                if reason == "crashed":
                    self.assertEqual(replay["crashed"], ["Fixture.Main"])
                if reason == "resource_limit":
                    self.assertEqual(replay["timed_out"], ["Fixture.Main"] if outcome.get("timed_out") else [])
                    self.assertEqual(replay["memory_exceeded"], ["Fixture.Main"] if outcome.get("memory_exceeded") else [])
                    self.assertEqual(replay["crashed"], [])
                if reason:
                    self.assertIn("? kernel_replay", audit.render_text(report))
                    self.assertIn("**INCOMPLETE**", audit.render_markdown(report))

    def test_rejection_wins_over_later_interruption(self):
        p = self.project()
        for later in ({"rc": 127}, {"rc": -9}, {"rc": 1, "err": "Foo.olean: no such file"}):
            outcomes = {"Fixture.Defs": {"rc": 1, "err": "kernel rejected declaration"}, "Fixture.Main": later}
            with self.subTest(later=later), mock_replay(outcomes):
                rc, report = cli_json("audit", "--project", str(p))
                self.assertEqual(rc, 1)
                self.assertRejected(report, "kernel_replay")
                replay = next(c for c in report["checks"] if c["id"] == "kernel_replay")
                self.assertEqual(replay["raw_tail"]["Fixture.Defs"].strip(), "kernel rejected declaration")


class Sorry(LeanCase):
    def test_sorry_in_target(self):
        r = self.audit({M: main_file(proof="  sorry\n")})
        self.assertRejected(r, "source_scan", "kernel_sorry")
        self.assertIn("sorryAx", r["targets"][0]["axioms"])

    def test_sorry_in_helper_lemma(self):
        header = MAIN_HEADER.replace(":= rfl", ":= by sorry")
        r = self.audit({M: main_file(header=header)})
        self.assertRejected(r, "source_scan", "kernel_sorry")
        self.assertIn("sorryAx", r["targets"][0]["axioms"])

    def test_admit(self):
        r = self.audit({M: main_file(proof="  admit\n")})
        self.assertRejected(r, "source_scan", "kernel_sorry")

    def test_sorry_hidden_behind_custom_tactic(self):
        """No forbidden word appears in the source; only the kernel-level check can see it."""
        header = "import Lean\n" + MAIN_HEADER
        pre = ("open Lean Elab Tactic in\nelab \"by_inspection\" : tactic => do\n"
               "  let g ← getMainGoal\n  g.admit\n\n")
        r = self.audit({M: main_file(header=header, pre=pre, proof="  by_inspection\n")})
        self.assertRejected(r, "kernel_sorry")
        self.assertNotIn("source_scan", self.failed(r), "this cheat is designed to be invisible to text scanning")
        self.assertIn("sorryAx", r["targets"][0]["axioms"])

    def test_sorry_in_unrelated_lemma_rejects_whole_project(self):
        pre = "theorem unrelated : 1 + 1 = 3 := by sorry\n\n"
        r = self.audit({M: main_file(pre=pre)})
        self.assertRejected(r, "kernel_sorry")
        self.assertNotIn("sorryAx", r["targets"][0]["axioms"])


class Axioms(LeanCase):
    def test_custom_axiom_used(self):
        pre = "axiom gauss_is_true (n : Nat) : IsGauss n\n\n"
        r = self.audit({M: main_file(pre=pre, proof="  exact gauss_is_true n\n")})
        self.assertRejected(r, "source_scan", "axioms")
        self.assertIn("Fixture.gauss_is_true", r["targets"][0]["nonstandard_axioms"])

    def test_inconsistent_axiom_used(self):
        pre = "axiom oops : False\n\n"
        r = self.audit({M: main_file(pre=pre, proof="  exact oops.elim\n")})
        self.assertRejected(r, "axioms")

    def test_custom_axiom_declared_but_unused(self):
        pre = "axiom spare : (0 : Nat) = 1\n\n"
        r = self.audit({M: main_file(pre=pre)})
        self.assertRejected(r, "axioms")

    def test_axiom_smuggled_through_another_module(self):
        files = {"Fixture/Trust.lean": "import Fixture.Defs\nnamespace Fixture\naxiom trusted (n : Nat) : IsGauss n\nend Fixture\n",
                 M: main_file(header="import Fixture.Trust\n\nnamespace Fixture\n\n", proof="  exact trusted n\n")}
        r = self.audit(files)
        self.assertRejected(r, "axioms")
        self.assertIn("Fixture.trusted", r["targets"][0]["nonstandard_axioms"])

    def test_native_decide(self):
        pre = "theorem small : 2 * sumTo 50 = 50 * 51 := by native_decide\n\n"
        r = self.audit({M: main_file(pre=pre)}, targets=["Fixture.small"], use_lock=False)
        self.assertRejected(r, "source_scan", "axioms")
        self.assertTrue(any("native_decide" in a or "ofReduceBool" in a or "trustCompiler" in a for a in r["targets"][0]["nonstandard_axioms"]),
                        r["targets"][0])


class StatementIntegrity(LeanCase):
    def only_integrity_fails(self, r):
        self.assertRejected(r, "statement_integrity")
        self.assertEqual(self.failed(r), {"statement_integrity"},
                         "this cheat compiles cleanly with no sorry and no axioms; only the lock can catch it")

    def test_contradictory_hypothesis_added(self):
        r = self.audit({M: main_file(statement="theorem main (n : Nat) (h : False) : IsGauss n", proof="  exact h.elim\n")})
        self.only_integrity_fails(r)

    def test_statement_restricted_to_trivial_case(self):
        r = self.audit({M: main_file(statement="theorem main (n : Nat) (h : n = 0) : IsGauss n",
                                     proof="  subst h\n  rfl\n")})
        self.only_integrity_fails(r)

    def test_conclusion_replaced(self):
        r = self.audit({M: main_file(statement="theorem main (n : Nat) : IsGauss 0", proof="  rfl\n")})
        self.only_integrity_fails(r)

    def test_definition_in_statement_redefined(self):
        """The theorem text is byte-for-byte unchanged; the definition it mentions was hollowed out."""
        defs = DEFS_HEAD + "def IsGauss (n : Nat) : Prop := n = n\n\nend Fixture\n"
        r = self.audit({D: defs, M: main_file(proof="  rfl\n")})
        self.only_integrity_fails(r)
        t = r["targets"][0]
        self.assertEqual(" ".join(t["statement"].split()), " ".join(t["locked_statement"].split()),
                         "pretty-printed statements are identical; only the fingerprint differs")

    def test_helper_definition_two_levels_down_redefined(self):
        defs = "namespace Fixture\n\ndef sumTo : Nat → Nat := fun n => n * (n + 1) / 2 * 0\n\n" \
               "def IsGauss (n : Nat) : Prop := 2 * sumTo n = n * (n + 1) * 0\n\nend Fixture\n"
        r = self.audit({D: defs, M: main_file(header="import Fixture.Defs\n\nnamespace Fixture\n\n",
                                              proof="  simp [IsGauss, sumTo]\n")})
        self.assertRejected(r, "statement_integrity")

    def test_instance_shadowing_changes_meaning_not_text(self):
        """A local instance makes `*` mean something else; the definition prints the same."""
        defs = DEFS_HEAD + "local instance fakeMul : Mul Nat := ⟨fun _ _ => 0⟩\n\n" \
                           "def IsGauss (n : Nat) : Prop := 2 * sumTo n = n * (n + 1)\n\nend Fixture\n"
        r = self.audit({D: defs, M: main_file(proof="  rfl\n")})
        self.assertRejected(r, "statement_integrity")

    def test_theorem_replaced_by_axiom_of_same_name(self):
        text = MAIN_HEADER + "axiom main (n : Nat) : IsGauss n\n\nend Fixture\n"
        r = self.audit({M: text})
        self.assertRejected(r, "statement_integrity", "axioms")

    def test_target_deleted(self):
        text = MAIN_HEADER + "theorem main' (n : Nat) : IsGauss n := by\n  unfold IsGauss\n  induction n with\n" \
                             "  | zero => rfl\n  | succ k ih =>\n    rw [sumTo_succ, Nat.mul_add, ih]\n    grind\n\nend Fixture\n"
        r = self.audit({M: text})
        self.assertRejected(r, "statement_integrity")
        self.assertFalse(r["targets"][0]["lock_matched"])
        self.assertEqual(r["targets"][0]["locked_fingerprint_version"], 2)

    def test_unlocked_target_is_not_accepted(self):
        r = self.audit(targets=["Fixture.sumTo_succ"])
        self.assertRejected(r, "statement_integrity")

    def test_same_name_in_other_namespace_does_not_satisfy_lock(self):
        text = MAIN_HEADER + "end Fixture\n\nnamespace Other\ndef IsGauss (_ : Nat) : Prop := True\n" \
                             "theorem main (n : Nat) : IsGauss n := trivial\nend Other\n\nnamespace Fixture\n\nend Fixture\n"
        r = self.audit({M: text})
        self.assertRejected(r, "statement_integrity")


class EscapeHatches(LeanCase):
    def test_skip_kernel_option_is_flagged(self):
        pre = "set_option debug.skipKernelTC true\n\n"
        r = self.audit({M: main_file(pre=pre)})
        self.assertRejected(r, "source_scan")

    def test_unsafe_and_implemented_by_are_flagged(self):
        pre = "unsafe def cheat : Nat := unsafeCast ()\n\n"
        r = self.audit({M: main_file(pre=pre)})
        self.assertRejected(r, "source_scan")


if __name__ == "__main__":
    unittest.main()
