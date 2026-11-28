"""Compiler-error normalization: real Lean failures must land in the right category."""

import unittest

from helpers import LeanCase, audit  # noqa: F401  (helpers sets sys.path)
from qed import diagnose

H = "import Fixture.Defs\n\nnamespace Fixture\n\n"
E = "\nend Fixture\n"

# name -> (Main.lean contents, expected category of the first error)
REAL_FAILURES = {
    "missing_local_module": ("import Fixture.DoesNotExist\n" + H + E, "missing_import"),
    "missing_package": ("import Mathlib.Tactic\n" + H + E, "missing_import"),
    "hallucinated_lemma": (H + "theorem t (n : Nat) : n + 0 = n := Nat.add_zero_totally_made_up n" + E, "unknown_identifier"),
    "hallucinated_rw_lemma": (H + "theorem t (n : Nat) : n + 0 = n := by rw [Nat.made_up_lemma]" + E, "unknown_identifier"),
    "hallucinated_field": (H + "theorem t (n : Nat) : n = n := n.frobnicate" + E, "unknown_identifier"),
    "application_type_mismatch": (H + "theorem t (n : Nat) (i : Int) : n ≤ n := Nat.le_of_eq i" + E, "type_mismatch"),
    "exact_type_mismatch": (H + "theorem t (a b : Nat) (h : a = b) : b = a := by exact h" + E, "type_mismatch"),
    "missing_instance": (H + "theorem t (α : Type) (a b : α) : a + b = b + a := rfl" + E, "instance_failed"),
    "unsolved_goals": (H + "theorem t (a b : Nat) : a + b = b + a ∧ a = a := by\n  constructor\n  · exact Nat.add_comm a b" + E, "tactic_failed"),
    "omega_fails": (H + "theorem t (a b : Nat) : a + b = b + a + 1 := by omega" + E, "tactic_failed"),
    "simp_no_progress": (H + "theorem t (a b : Nat) (f : Nat → Nat) : f a = f b := by simp" + E, "tactic_failed"),
    "rewrite_fails": (H + "theorem t (a b : Nat) : a + b = b + a := by rw [Nat.mul_comm]" + E, "tactic_failed"),
    "decide_false": (H + "theorem t : 2 + 2 = 5 := by decide" + E, "tactic_failed"),
    "grind_fails": (H + "theorem t (a b : Nat) : a * b = a + b := by grind" + E, "tactic_failed"),
    "heartbeats": (H + "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 300 in\n"
                       "theorem t : sumTo 3000 = 4501500 := by decide" + E, "timeout"),
    "recursion_depth": (H + "theorem t : sumTo 100000 = 5000050000 := by rfl" + E, "timeout"),
    "stray_token": (H + "theorem t : 1 = 1 := by rfl )" + E, "syntax_error"),
    "missing_term": (H + "theorem t : 1 = 1 :=" + E, "syntax_error"),
}


class RealCompilerErrors(LeanCase):
    def test_each_failure_is_categorized(self):
        for name, (text, expected) in REAL_FAILURES.items():
            with self.subTest(name):
                r = self.audit({"Fixture/Main.lean": text})
                self.assertRejected(r, "build")
                errors = [d for d in r["diagnostics"] if d["severity"] == "error"]
                self.assertTrue(errors, "no diagnostics parsed")
                self.assertEqual(errors[0]["category"], expected, errors[0]["message"][:300])
                self.assertIn(expected, r["checks"][1]["error_categories"])
                self.assertTrue(errors[0]["hint"])
                if expected != "missing_import":
                    self.assertEqual(errors[0]["file"], "Fixture/Main.lean")
                    self.assertGreater(errors[0]["line"], 0)

    def test_wall_clock_timeout_is_reported_as_timeout(self):
        text = H + "partial def spin (n : Nat) : Nat := spin (n + 1)\n#eval spin 0" + E
        p = self.project({"Fixture/Main.lean": text})
        r = audit.audit_project(p, ["Fixture.main"], timeout=4)
        self.assertRejected(r, "build")
        self.assertEqual(r["diagnostics"][0]["category"], "timeout")


class MessageClassification(unittest.TestCase):
    """Messages from Mathlib tactics, checked against literal compiler text."""

    CASES = [
        ("linarith failed to find a contradiction", "tactic_failed"),
        ("nlinarith failed to find a contradiction", "tactic_failed"),
        ("ring failed, ring_nf subsidiary goal", "tactic_failed"),
        ("Tactic `positivity` failed: could not prove", "tactic_failed"),
        ("unknown identifier 'Finset.sum_comm_made_up'", "unknown_identifier"),
        ("unknown constant 'Real.rpow_natCast_wrong'", "unknown_identifier"),
        ("unknown namespace 'BigOperatorsOld'", "unknown_identifier"),
        ("object file './.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Foo.olean' of module Mathlib.Foo does not exist", "missing_import"),
        ("unknown module prefix 'Mathlib'", "missing_import"),
        ("type mismatch\n  h\nhas type\n  (n : ℝ) ≤ m\nbut is expected to have type\n  n ≤ m", "type_mismatch"),
        ("failed to synthesize\n  Fintype α", "instance_failed"),
        ("(deterministic) timeout at `isDefEq`, maximum number of heartbeats (200000) has been reached", "timeout"),
        ("unexpected token ':='; expected term", "syntax_error"),
        ("declaration uses 'sorry'", "sorry"),
        ("something entirely new", "other"),
    ]

    def test_classify(self):
        for msg, cat in self.CASES:
            with self.subTest(msg[:40]):
                self.assertEqual(diagnose.classify(msg), cat)

    def test_parses_both_lean_and_lake_layouts(self):
        out = ("✖ [4/8] Building Foo\ntrace: .> LEAN_PATH=... lean Foo.lean\n"
               "error: Foo.lean:3:4: unknown identifier 'x'\n"
               "Foo/Bar.lean:10:2: error: unsolved goals\n⊢ False\n"
               "warning: Foo.lean:7:8: declaration uses 'sorry'\nerror: Lean exited with code 1\n")
        d = diagnose.parse(out)
        self.assertEqual([(x["file"], x["line"], x["category"]) for x in d],
                         [("Foo.lean", 3, "unknown_identifier"), ("Foo/Bar.lean", 10, "tactic_failed"), ("Foo.lean", 7, "sorry")])
        self.assertIn("⊢ False", d[1]["message"])
        self.assertEqual(set(diagnose.CATEGORIES) >= {"missing_import", "unknown_identifier", "type_mismatch", "tactic_failed", "timeout"}, True)


if __name__ == "__main__":
    unittest.main()
