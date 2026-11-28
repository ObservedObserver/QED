module

public import Research.Defs
public import Research.Kite
public import Research.WelfareCap

/-!
# The kite lemma for approximate Nash equilibria: target statements

(a) `Research.kite_mixing`, (b) `Research.welfare_cap`, (c) `Research.welfare_cap_sharp`.
-/

public section

namespace Research

/-- **(a) Kite mixing.** In a bimatrix game `(R, C)` with entries in `[0, 1]` and `s ∈ (0, 1/2)`,
if the regret pair `(f1(x, y), f2(x, y))` of a profile `(x, y)` lies in the kite `K_s`, then
the game has an `s`-approximate Nash equilibrium `(x', y')`. -/
theorem kite_mixing {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (R C : ι → κ → ℝ) (hR : IsPayoffMatrix R) (hC : IsPayoffMatrix C)
    (s : ℝ) (hs0 : 0 < s) (hs : s < 1 / 2)
    (x : ι → ℝ) (y : κ → ℝ) (hx : IsMixed x) (hy : IsMixed y)
    (hK : InKite s (f1 R x y) (f2 C x y)) :
    ∃ (x' : ι → ℝ) (y' : κ → ℝ), IsApproxNash R C s x' y' :=
  ⟨_, _, kite_mixing_explicit R C hR hC s hs0 x y hx hy hK⟩

/-- **(b) Welfare cap.** For `r ∈ (0, 1/2)` and `X, Y ∈ [0, 1]`, if
`max{(1 − r)(1 − X) + r(1 − Y), r(1 − X) + (1 − r)(1 − Y)} > r` then `X + Y < 2 − r/(1 − r)`. -/
theorem welfare_cap (r X Y : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (h : WelfareHyp r X Y) :
    X + Y < 2 - r / (1 - r) :=
  welfare_cap_of_le_half r X Y (le_of_lt hr) hX1 hY1 h

/-- **(c) Sharpness.** For every `r ∈ (0, 1/2)` and every `ε > 0` there are `X, Y ∈ [0, 1]`
satisfying the hypothesis of (b) with `X + Y > 2 − r/(1 − r) − ε`. -/
theorem welfare_cap_sharp (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ X Y : ℝ, 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧ WelfareHyp r X Y ∧
      2 - r / (1 - r) - ε < X + Y := by
  obtain ⟨h0, h1, hw, hb⟩ := welfare_cap_sharp_witness r hr0 hr ε hε
  exact ⟨_, 1, h0, h1, zero_le_one, le_refl 1, hw, hb⟩

end Research
