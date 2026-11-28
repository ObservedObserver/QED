import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Smoke test used by `qed doctor`: a tiny Mathlib-backed theorem. If this file
compiles, Lean 4, Lake and the precompiled Mathlib cache are all working.
-/

namespace Research

theorem doctor_smoke (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

theorem doctor_smoke_order (x y : ℚ) (h : x < y) : x < (x + y) / 2 := by
  linarith

end Research
