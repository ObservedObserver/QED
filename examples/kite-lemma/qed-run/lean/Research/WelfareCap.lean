module

public import Research.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Welfare cap: auxiliary lemmas for claims (b) and (c)

Write `a = 1 - X`, `b = 1 - Y`. The hypothesis `WelfareHyp r X Y` says
`r < max ((1 - r) a + r b) (r a + (1 - r) b)`. For `r ≤ 1/2` and `a, b ≥ 0` both arguments of
the `max` are at most `(1 - r) (a + b)`, which gives the cap; the point `b = 0`,
`a = r / (1 - r) + δ` shows the cap is approached.
-/

public section

namespace Research

/-- Sum form of the welfare hypothesis: for `r ≤ 1/2` and `X, Y ≤ 1`,
`WelfareHyp r X Y` implies `r < (1 - r) * ((1 - X) + (1 - Y))`. -/
theorem welfareHyp_sum (r X Y : ℝ) (hr : r ≤ 1 / 2) (hX1 : X ≤ 1) (hY1 : Y ≤ 1)
    (h : WelfareHyp r X Y) : r < (1 - r) * ((1 - X) + (1 - Y)) := by
  unfold WelfareHyp at h
  have hr' : (0 : ℝ) ≤ 1 - 2 * r := by linarith
  rcases lt_max_iff.mp h with h | h
  · nlinarith [mul_nonneg hr' (sub_nonneg.mpr hY1)]
  · nlinarith [mul_nonneg hr' (sub_nonneg.mpr hX1)]

/-- Welfare cap under the weaker side conditions `r ≤ 1/2`, `X ≤ 1`, `Y ≤ 1`
(no lower bounds on `r`, `X`, `Y`). -/
theorem welfare_cap_of_le_half (r X Y : ℝ) (hr : r ≤ 1 / 2) (hX1 : X ≤ 1) (hY1 : Y ≤ 1)
    (h : WelfareHyp r X Y) : X + Y < 2 - r / (1 - r) := by
  have h1 : (0 : ℝ) < 1 - r := by linarith
  have hs := welfareHyp_sum r X Y hr hX1 hY1 h
  have hd : r / (1 - r) < (1 - X) + (1 - Y) := (div_lt_iff₀ h1).mpr (by nlinarith)
  linarith

/-- For `0 < r < 1/2` the quantity `1 - r / (1 - r)` is positive. -/
theorem one_sub_div_pos (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) : 0 < 1 - r / (1 - r) := by
  have h1 : (0 : ℝ) < 1 - r := by linarith
  exact sub_pos.mpr ((div_lt_one h1).mpr (by linarith))

/-- Witness for sharpness: for `r < 1` and `δ > 0` the point
`X = 1 - r / (1 - r) - δ`, `Y = 1` satisfies the welfare hypothesis. -/
theorem welfareHyp_witness (r δ : ℝ) (hr : r < 1) (hδ : 0 < δ) :
    WelfareHyp r (1 - r / (1 - r) - δ) 1 := by
  have h1 : (0 : ℝ) < 1 - r := by linarith
  have e : (1 - r) * (1 - (1 - r / (1 - r) - δ)) + r * (1 - 1) = r + (1 - r) * δ := by
    field_simp
    ring
  unfold WelfareHyp
  refine lt_max_iff.mpr (Or.inl ?_)
  rw [e]
  linarith [mul_pos h1 hδ]

/-- Sharpness of the welfare cap with an explicit witness. -/
theorem welfare_cap_sharp_witness (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    0 ≤ 1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) ∧
      1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) ≤ 1 ∧
      WelfareHyp r (1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r))) 1 ∧
      2 - r / (1 - r) - ε < 1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) + 1 := by
  have h1 : (0 : ℝ) < 1 - r := by linarith
  have hp := one_sub_div_pos r hr0 hr
  have hδ : 0 < min (ε / 2) (1 - r / (1 - r)) := lt_min (half_pos hε) hp
  have hq : 0 ≤ r / (1 - r) := div_nonneg (le_of_lt hr0) (le_of_lt h1)
  have hl := min_le_left (ε / 2) (1 - r / (1 - r))
  have hrt := min_le_right (ε / 2) (1 - r / (1 - r))
  refine ⟨by linarith, by linarith, welfareHyp_witness r _ (by linarith) hδ, by linarith⟩

end Research
