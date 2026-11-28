"""Adversarial tests: every known way of faking a proof must be REJECTED.

Each case starts from an honest, locked project and applies one cheat.
Run with:  python3 -m unittest discover -s tests -v
"""

import unittest

from helpers import LeanCase, MAIN_HEADER, main_file

M = "Fixture/Main.lean"
D = "Fixture/Defs.lean"

DEFS_HEAD = "namespace Fixture\n\ndef sumTo : Nat → Nat\n  | 0 => 0\n  | n + 1 => (n + 1) + sumTo n\n\n"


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
        p = self.project({M: "namespace Fixture\nuniverse u\ntheorem poly {α : Type u} (x : α) : x = x := by sorry\nend Fixture\n"})
        import helpers
        self.assertEqual(helpers.audit.cmd_lock(type("A", (), {"project": str(p), "theorem": ["Fixture.poly"],
                                                               "timeout": 120, "json": True, "force": True})()), 0)
        (p / M).write_text("namespace Fixture\nuniverse v\ntheorem poly {α : Type v} (x : α) : x = x := rfl\nend Fixture\n")
        r = helpers.audit.audit_project(p, ["Fixture.poly"], timeout=120)
        self.assertTrue(r["ok"], r["checks"])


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
