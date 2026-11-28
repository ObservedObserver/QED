import Mathlib.Tactic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# The kite lemma for approximate Nash equilibria

* `Kite.kite_mixing` (and the `Fin`-indexed version `Kite.kite_mixing_fin`): claim (a).
* `Kite.welfare_cap`: claim (b).
* `Kite.welfare_cap_sharp`: claim (c).
-/

namespace Kite

open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- A mixed strategy: a probability vector. -/
def IsStrategy {α : Type*} [Fintype α] (x : α → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- Row player's regret `f1(x,y) = max_i (R y)_i - xᵀ R y`. -/
noncomputable def regretRow (R : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => (R *ᵥ y) i) - x ⬝ᵥ (R *ᵥ y)

/-- Column player's regret `f2(x,y) = max_j (xᵀ C)_j - xᵀ C y`. -/
noncomputable def regretCol (C : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun j => (x ᵥ* C) j) - (x ᵥ* C) ⬝ᵥ y

/-- `xᵀ C y` may be bracketed either way. -/
theorem regretCol_eq (C : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    regretCol C x y = univ.sup' univ_nonempty (fun j => (x ᵥ* C) j) - x ⬝ᵥ (C *ᵥ y) := by
  unfold regretCol
  rw [dotProduct_mulVec]

/-- `(x, y)` is an `s`-approximate Nash equilibrium of the bimatrix game `(R, C)`. -/
def IsApproxNash (s : ℝ) (R C : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  IsStrategy x ∧ IsStrategy y ∧ regretRow R x y ≤ s ∧ regretCol C x y ≤ s

/-- Membership of `(r1, r2)` in the `s`-kite `K_s`. -/
def InKite (s r1 r2 : ℝ) : Prop :=
  0 ≤ r1 ∧ 0 ≤ r2 ∧ (1 - s) * r1 + s * r2 ≤ s ∧ s * r1 + (1 - s) * r2 ≤ s

theorem regretRow_transpose (C : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    regretRow Cᵀ y x = regretCol C x y := by
  unfold regretRow regretCol
  rw [mulVec_transpose, dotProduct_comm]

theorem regretCol_transpose (R : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    regretCol Rᵀ y x = regretRow R x y := by
  unfold regretRow regretCol
  rw [vecMul_transpose, dotProduct_comm]

/-- Mixing the row strategy with a pure best response to `y`, with weight `δ`. -/
theorem mix_row (R C : Matrix ι κ ℝ) (hC0 : ∀ i j, 0 ≤ C i j) (hC1 : ∀ i j, C i j ≤ 1)
    {x : ι → ℝ} {y : κ → ℝ} (hx : IsStrategy x) (hy : IsStrategy y) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ x' : ι → ℝ, IsStrategy x' ∧ regretRow R x' y = (1 - δ) * regretRow R x y ∧
      regretCol C x' y ≤ (1 - δ) * regretCol C x y + δ := by
  classical
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) (fun i => (R *ᵥ y) i)
  have h1δ : 0 ≤ 1 - δ := by linarith
  have hvm : ∀ j, (((1 - δ) • x + δ • Pi.single i (1 : ℝ)) ᵥ* C) j
      = (1 - δ) * (x ᵥ* C) j + δ * C i j := by
    intro j
    simp [add_vecMul, smul_vecMul]
  refine ⟨(1 - δ) • x + δ • Pi.single i (1 : ℝ), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k
    have h1 : 0 ≤ (Pi.single i (1 : ℝ) : ι → ℝ) k := by
      by_cases h : k = i <;> simp [Pi.single_apply, h]
    have h2 := hx.1 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp [sum_add_distrib, ← mul_sum, hx.2]
  · unfold regretRow
    rw [hi]
    simp only [add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
    ring
  · unfold regretCol
    have hsup : univ.sup' univ_nonempty
        (fun j => (((1 - δ) • x + δ • Pi.single i (1 : ℝ)) ᵥ* C) j)
        ≤ (1 - δ) * univ.sup' univ_nonempty (fun j => (x ᵥ* C) j) + δ := by
      apply sup'_le
      intro j _
      rw [hvm]
      have h3 : (x ᵥ* C) j ≤ univ.sup' univ_nonempty (fun j => (x ᵥ* C) j) :=
        le_sup' (fun j => (x ᵥ* C) j) (mem_univ j)
      nlinarith [mul_le_mul_of_nonneg_left h3 h1δ, mul_le_mul_of_nonneg_left (hC1 i j) hδ0]
    have hdot : (((1 - δ) • x + δ • Pi.single i (1 : ℝ)) ᵥ* C) ⬝ᵥ y
        = (1 - δ) * ((x ᵥ* C) ⬝ᵥ y) + δ * ∑ j, C i j * y j := by
      simp only [dotProduct, hvm, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    have hnn : 0 ≤ ∑ j, C i j * y j :=
      sum_nonneg (fun j _ => mul_nonneg (hC0 i j) (hy.1 j))
    rw [hdot]
    nlinarith [mul_nonneg hδ0 hnn]

/-- Mixing the column strategy with a pure best response to `x`, with weight `δ`. -/
theorem mix_col (R C : Matrix ι κ ℝ) (hR0 : ∀ i j, 0 ≤ R i j) (hR1 : ∀ i j, R i j ≤ 1)
    {x : ι → ℝ} {y : κ → ℝ} (hx : IsStrategy x) (hy : IsStrategy y) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ y' : κ → ℝ, IsStrategy y' ∧ regretCol C x y' = (1 - δ) * regretCol C x y ∧
      regretRow R x y' ≤ (1 - δ) * regretRow R x y + δ := by
  obtain ⟨y', hy', h1, h2⟩ := mix_row Cᵀ Rᵀ (fun j i => hR0 i j) (fun j i => hR1 i j)
    hy hx hδ0 hδ1
  rw [regretRow_transpose, regretRow_transpose] at h1
  rw [regretCol_transpose, regretCol_transpose] at h2
  exact ⟨y', hy', h1, h2⟩

/-- The arithmetic behind the choice `δ = 1 - s / a`. -/
theorem kite_arith {s a b : ℝ} (hs : 0 < s) (ha : s < a) (hk : (1 - s) * a + s * b ≤ s) :
    0 ≤ 1 - s / a ∧ 1 - s / a ≤ 1 ∧ (1 - (1 - s / a)) * a = s ∧
      (1 - (1 - s / a)) * b + (1 - s / a) ≤ s := by
  have ha0 : 0 < a := hs.trans ha
  have ht : s / a * a = s := div_mul_cancel₀ s ha0.ne'
  have ht0 : 0 < s / a := div_pos hs ha0
  have ht1 : s / a < 1 := (div_lt_one ha0).2 ha
  have e : (s / a * b + 1 - s / a - s) * a = s * b + a - s - s * a := by
    calc (s / a * b + 1 - s / a - s) * a = (s / a * a) * b + a - s / a * a - s * a := by ring
      _ = s * b + a - s - s * a := by rw [ht]
  have h3 : s / a * b + 1 - s / a - s ≤ 0 := by
    by_contra h
    push_neg at h
    have := mul_pos h ha0
    linarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [sub_sub_cancel]; exact ht
  · rw [sub_sub_cancel]; linarith

/-- **(a) Kite mixing.** If the regret pair of a profile `(x, y)` of a `[0,1]`-valued bimatrix
game lies in the `s`-kite, `s ∈ (0, 1/2)`, then the game has an `s`-approximate Nash
equilibrium. -/
theorem kite_mixing (R C : Matrix ι κ ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    {s : ℝ} (hs0 : 0 < s) (_hs : s < 1 / 2)
    {x : ι → ℝ} {y : κ → ℝ} (hx : IsStrategy x) (hy : IsStrategy y)
    (hK : InKite s (regretRow R x y) (regretCol C x y)) :
    ∃ (x' : ι → ℝ) (y' : κ → ℝ), IsApproxNash s R C x' y' := by
  obtain ⟨-, -, k1, k2⟩ := hK
  by_cases h1 : regretRow R x y ≤ s
  · by_cases h2 : regretCol C x y ≤ s
    · exact ⟨x, y, hx, hy, h1, h2⟩
    · push_neg at h2
      obtain ⟨d0, d1, e1, e2⟩ := kite_arith (b := regretRow R x y) hs0 h2 (by linarith)
      obtain ⟨y', hy', g1, g2⟩ := mix_col R C (fun i j => (hR i j).1) (fun i j => (hR i j).2)
        hx hy d0 d1
      exact ⟨x, y', hx, hy', g2.trans e2, (g1.trans e1).le⟩
  · push_neg at h1
    obtain ⟨d0, d1, e1, e2⟩ := kite_arith (b := regretCol C x y) hs0 h1 k1
    obtain ⟨x', hx', g1, g2⟩ := mix_row R C (fun i j => (hC i j).1) (fun i j => (hC i j).2)
      hx hy d0 d1
    exact ⟨x', y, hx', hy, (g1.trans e1).le, g2.trans e2⟩

/-- Claim (a) literally for `m × n` matrices with `m, n ≥ 1` (written `m + 1`, `n + 1`). -/
theorem kite_mixing_fin (m n : ℕ) (R C : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2)
    {x : Fin (m + 1) → ℝ} {y : Fin (n + 1) → ℝ} (hx : IsStrategy x) (hy : IsStrategy y)
    (hK : InKite s (regretRow R x y) (regretCol C x y)) :
    ∃ (x' : Fin (m + 1) → ℝ) (y' : Fin (n + 1) → ℝ), IsApproxNash s R C x' y' :=
  kite_mixing R C hR hC hs0 hs hx hy hK

/-- **(b) Welfare cap.** -/
theorem welfare_cap {r X Y : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2)
    (hX : X ∈ Set.Icc (0 : ℝ) 1) (hY : Y ∈ Set.Icc (0 : ℝ) 1)
    (h : max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y)) > r) :
    X + Y < 2 - r / (1 - r) := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 ≤ 1 - 2 * r := by linarith
  have ha : 0 ≤ 1 - X := by linarith [hX.2]
  have hb : 0 ≤ 1 - Y := by linarith [hY.2]
  suffices hsuff : r / (1 - r) < (1 - X) + (1 - Y) by linarith
  rw [div_lt_iff₀ h1]
  rcases lt_max_iff.1 h with h | h
  · nlinarith [mul_nonneg hb h2]
  · nlinarith [mul_nonneg ha h2]

/-- **(c) Sharpness** of the constant `2 - r / (1 - r)` in (b). -/
theorem welfare_cap_sharp {r ε : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (hε : 0 < ε) :
    ∃ X Y : ℝ, X ∈ Set.Icc (0 : ℝ) 1 ∧ Y ∈ Set.Icc (0 : ℝ) 1 ∧
      max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y)) > r ∧
      X + Y > 2 - r / (1 - r) - ε := by
  have h1 : 0 < 1 - r := by linarith
  have hq0 : 0 < r / (1 - r) := div_pos hr0 h1
  have hq1 : r / (1 - r) < 1 := (div_lt_one h1).2 (by linarith)
  have hq : (1 - r) * (r / (1 - r)) = r := mul_div_cancel₀ r h1.ne'
  have hm : 0 < min ε (1 - r / (1 - r)) := lt_min hε (by linarith)
  have hm1 := min_le_left ε (1 - r / (1 - r))
  have hm2 := min_le_right ε (1 - r / (1 - r))
  refine ⟨1 - r / (1 - r) - min ε (1 - r / (1 - r)) / 2, 1, ⟨by linarith, by linarith⟩,
    ⟨by norm_num, by norm_num⟩, ?_, by linarith⟩
  refine lt_max_iff.2 (Or.inl ?_)
  nlinarith [mul_pos h1 hm]

end Kite

#print axioms Kite.kite_mixing
#print axioms Kite.kite_mixing_fin
#print axioms Kite.welfare_cap
#print axioms Kite.welfare_cap_sharp
