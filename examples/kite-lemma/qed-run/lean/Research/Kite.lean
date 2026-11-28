module

public import Research.Defs
public import Mathlib.Tactic

/-!
# Kite mixing with an explicit witness

Supporting lemmas for claim (a). The construction: if both regrets of `(x, y)` are `≤ s`, keep
`(x, y)`; otherwise the player whose regret `r` exceeds `s` moves to the mixture that puts
weight `s / r` on the old strategy and weight `1 - s / r` on a best response to the opponent.
-/

@[expose] public section

namespace Research

variable {ι κ : Type*}

/-- The convex combination `a • p + (1 - a) • q` of two strategies (weight `a` on `p`). -/
def mixv {α : Type*} (a : ℝ) (p q : α → ℝ) : α → ℝ :=
  fun i => a * p i + (1 - a) * q i

open Classical in
/-- The pure strategy concentrated on `i` (the vertex `e_i` of the simplex). -/
noncomputable def pureStrat {α : Type*} (i : α) : α → ℝ :=
  fun a => if a = i then 1 else 0

theorem isMixed_mixv {α : Type*} [Fintype α] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {p q : α → ℝ} (hp : IsMixed p) (hq : IsMixed q) : IsMixed (mixv a p q) := by
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := mul_nonneg ha0 (hp.1 i)
    have h2 := mul_nonneg (sub_nonneg.mpr ha1) (hq.1 i)
    simp only [mixv]; linarith
  · simp only [mixv, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]; ring

theorem isMixed_pureStrat {α : Type*} [Fintype α] (i : α) : IsMixed (pureStrat i) := by
  refine ⟨fun a => ?_, ?_⟩
  · simp only [pureStrat]; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single i (fun b _ hb => by simp [pureStrat, hb])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp [pureStrat]

theorem vecMulAt_mixv [Fintype ι] (a : ℝ) (p q : ι → ℝ) (A : ι → κ → ℝ) (j : κ) :
    vecMulAt (mixv a p q) A j = a * vecMulAt p A j + (1 - a) * vecMulAt q A j := by
  simp only [vecMulAt, mixv, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mulVecAt_mixv [Fintype κ] (a : ℝ) (A : ι → κ → ℝ) (p q : κ → ℝ) (i : ι) :
    mulVecAt A (mixv a p q) i = a * mulVecAt A p i + (1 - a) * mulVecAt A q i := by
  simp only [mulVecAt, mixv, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem bilin_mixv_left [Fintype ι] [Fintype κ] (a : ℝ) (p q : ι → ℝ) (A : ι → κ → ℝ)
    (y : κ → ℝ) : bilin (mixv a p q) A y = a * bilin p A y + (1 - a) * bilin q A y := by
  simp only [bilin, mixv, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bilin_mixv_right [Fintype ι] [Fintype κ] (a : ℝ) (x : ι → ℝ) (A : ι → κ → ℝ)
    (p q : κ → ℝ) : bilin x A (mixv a p q) = a * bilin x A p + (1 - a) * bilin x A q := by
  simp only [bilin, mixv, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `xᵀ A y = ∑_i x_i (A y)_i`. -/
theorem bilin_eq_sum_mulVecAt [Fintype ι] [Fintype κ] (x : ι → ℝ) (A : ι → κ → ℝ) (y : κ → ℝ) :
    bilin x A y = ∑ i, x i * mulVecAt A y i := by
  simp only [bilin, mulVecAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `xᵀ A y = ∑_j (xᵀ A)_j y_j`. -/
theorem bilin_eq_sum_vecMulAt [Fintype ι] [Fintype κ] (x : ι → ℝ) (A : ι → κ → ℝ) (y : κ → ℝ) :
    bilin x A y = ∑ j, vecMulAt x A j * y j := by
  simp only [bilin, vecMulAt, Finset.sum_mul]
  exact Finset.sum_comm

theorem bilin_pureStrat_left [Fintype ι] [Fintype κ] (i : ι) (A : ι → κ → ℝ) (y : κ → ℝ) :
    bilin (pureStrat i) A y = mulVecAt A y i := by
  rw [bilin_eq_sum_mulVecAt, Finset.sum_eq_single i (fun b _ hb => by simp [pureStrat, hb])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp [pureStrat]

theorem bilin_pureStrat_right [Fintype ι] [Fintype κ] (x : ι → ℝ) (A : ι → κ → ℝ) (j : κ) :
    bilin x A (pureStrat j) = vecMulAt x A j := by
  rw [bilin_eq_sum_vecMulAt, Finset.sum_eq_single j (fun b _ hb => by simp [pureStrat, hb])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp [pureStrat]

theorem vecMulAt_le_one [Fintype ι] {A : ι → κ → ℝ} (hA : IsPayoffMatrix A) {x : ι → ℝ}
    (hx : IsMixed x) (j : κ) : vecMulAt x A j ≤ 1 := by
  calc vecMulAt x A j = ∑ i, x i * A i j := rfl
    _ ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (hA i j).2 (hx.1 i); linarith
    _ = 1 := hx.2

theorem mulVecAt_le_one [Fintype κ] {A : ι → κ → ℝ} (hA : IsPayoffMatrix A) {y : κ → ℝ}
    (hy : IsMixed y) (i : ι) : mulVecAt A y i ≤ 1 := by
  calc mulVecAt A y i = ∑ j, A i j * y j := rfl
    _ ≤ ∑ j, y j := Finset.sum_le_sum fun j _ => by
        have := mul_le_mul_of_nonneg_left (hA i j).2 (hy.1 j); linarith
    _ = 1 := hy.2

theorem bilin_nonneg [Fintype ι] [Fintype κ] {A : ι → κ → ℝ} (hA : IsPayoffMatrix A)
    {x : ι → ℝ} (hx : IsMixed x) {y : κ → ℝ} (hy : IsMixed y) : 0 ≤ bilin x A y :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hx.1 i) (hA i j).1) (hy.1 j)

/-- The scalar inequality behind the construction: with `a = s / r1` the bound
`a * r2 + (1 - a)` on the other player's new regret is `≤ s` exactly when `(r1, r2)` satisfies
the kite inequality `(1 - s) r1 + s r2 ≤ s`. -/
theorem kite_scalar {s r1 r2 : ℝ} (hs0 : 0 < s) (h1 : s < r1) (hK : (1 - s) * r1 + s * r2 ≤ s) :
    s / r1 * r2 + (1 - s / r1) ≤ s := by
  have hr1 : 0 < r1 := lt_trans hs0 h1
  have : s / r1 * r2 + (1 - s / r1) = (s * r2 + r1 - s) / r1 := by
    field_simp; ring
  rw [this, div_le_iff₀ hr1]; linarith

/-- **Row mixing.** `R` arbitrary, `C` with entries in `[0, 1]`, `s > 0`. If the row regret
`f1 R x y` exceeds `s`, the kite inequality `(1 - s) f1 + s f2 ≤ s` holds, and `xh` is ANY mixed
strategy that is a best response to `y`, then
`((s / f1) • x + (1 - s / f1) • xh, y)` is an `s`-approximate Nash equilibrium. -/
theorem kite_row_mix [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (R C : ι → κ → ℝ) (hC : IsPayoffMatrix C) {s : ℝ} (hs0 : 0 < s)
    {x : ι → ℝ} {y : κ → ℝ} (hx : IsMixed x) (hy : IsMixed y)
    {xh : ι → ℝ} (hxh : IsMixed xh) (hbr : ∀ i, mulVecAt R y i ≤ bilin xh R y)
    (h1 : s < f1 R x y) (hK : (1 - s) * f1 R x y + s * f2 C x y ≤ s) :
    IsApproxNash R C s (mixv (s / f1 R x y) x xh) y := by
  have hsc := kite_scalar hs0 h1 hK
  have hr1 : 0 < f1 R x y := lt_trans hs0 h1
  have ha0 : 0 ≤ s / f1 R x y := (div_pos hs0 hr1).le
  have ha1 : s / f1 R x y ≤ 1 := (div_le_one hr1).mpr h1.le
  have har : s / f1 R x y * f1 R x y = s := div_mul_cancel₀ s hr1.ne'
  generalize s / f1 R x y = a at *
  refine ⟨isMixed_mixv ha0 ha1 hx hxh, hy, ?_, ?_⟩
  · have hS : Finset.univ.sup' Finset.univ_nonempty (fun i => mulVecAt R y i) ≤ bilin xh R y :=
      Finset.sup'_le _ _ fun i _ => hbr i
    have hm := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr ha1)
    simp only [f1, bilin_mixv_left] at har ⊢
    nlinarith
  · have hB := bilin_nonneg hC hxh hy
    have hm := mul_nonneg (sub_nonneg.mpr ha1) hB
    simp only [f2, bilin_mixv_left] at hsc ⊢
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun j _ => ?_
    rw [vecMulAt_mixv]
    have hj : vecMulAt x C j ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => vecMulAt x C j) :=
      Finset.le_sup' (fun j => vecMulAt x C j) (Finset.mem_univ j)
    have h2 := mul_le_mul_of_nonneg_left hj ha0
    have h3 := mul_le_mul_of_nonneg_left (vecMulAt_le_one hC hxh j) (sub_nonneg.mpr ha1)
    nlinarith

/-- **Column mixing** (mirror image of `kite_row_mix`): `C` arbitrary, `R` with entries in
`[0, 1]`, `s > 0`, column regret `f2 C x y > s`, kite inequality `s f1 + (1 - s) f2 ≤ s`, and
`yh` any mixed best response to `x`. -/
theorem kite_col_mix [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (R C : ι → κ → ℝ) (hR : IsPayoffMatrix R) {s : ℝ} (hs0 : 0 < s)
    {x : ι → ℝ} {y : κ → ℝ} (hx : IsMixed x) (hy : IsMixed y)
    {yh : κ → ℝ} (hyh : IsMixed yh) (hbr : ∀ j, vecMulAt x C j ≤ bilin x C yh)
    (h2 : s < f2 C x y) (hK : s * f1 R x y + (1 - s) * f2 C x y ≤ s) :
    IsApproxNash R C s x (mixv (s / f2 C x y) y yh) := by
  have hsc := kite_scalar (r2 := f1 R x y) hs0 h2 (by linarith)
  have hr2 : 0 < f2 C x y := lt_trans hs0 h2
  have ha0 : 0 ≤ s / f2 C x y := (div_pos hs0 hr2).le
  have ha1 : s / f2 C x y ≤ 1 := (div_le_one hr2).mpr h2.le
  have har : s / f2 C x y * f2 C x y = s := div_mul_cancel₀ s hr2.ne'
  generalize s / f2 C x y = a at *
  refine ⟨hx, isMixed_mixv ha0 ha1 hy hyh, ?_, ?_⟩
  · have hB := bilin_nonneg hR hx hyh
    have hm := mul_nonneg (sub_nonneg.mpr ha1) hB
    simp only [f1, bilin_mixv_right] at hsc ⊢
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun i _ => ?_
    rw [mulVecAt_mixv]
    have hi : mulVecAt R y i ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => mulVecAt R y i) :=
      Finset.le_sup' (fun i => mulVecAt R y i) (Finset.mem_univ i)
    have h2 := mul_le_mul_of_nonneg_left hi ha0
    have h3 := mul_le_mul_of_nonneg_left (mulVecAt_le_one hR hyh i) (sub_nonneg.mpr ha1)
    nlinarith
  · have hS : Finset.univ.sup' Finset.univ_nonempty (fun j => vecMulAt x C j) ≤ bilin x C yh :=
      Finset.sup'_le _ _ fun j _ => hbr j
    have hm := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr ha1)
    simp only [f2, bilin_mixv_right] at har ⊢
    nlinarith

theorem exists_bestRow [Fintype ι] [Nonempty ι] [Fintype κ] (R : ι → κ → ℝ) (y : κ → ℝ) :
    ∃ i, ∀ i', mulVecAt R y i' ≤ mulVecAt R y i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => mulVecAt R y i)
    Finset.univ_nonempty
  exact ⟨i, fun i' => hi i' (Finset.mem_univ i')⟩

theorem exists_bestCol [Fintype ι] [Fintype κ] [Nonempty κ] (C : ι → κ → ℝ) (x : ι → ℝ) :
    ∃ j, ∀ j', vecMulAt x C j' ≤ vecMulAt x C j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => vecMulAt x C j)
    Finset.univ_nonempty
  exact ⟨j, fun j' => hj j' (Finset.mem_univ j')⟩

/-- A pure best response of the row player to `y` (a maximiser of `i ↦ (R y)_i`). -/
noncomputable def bestRow [Fintype ι] [Nonempty ι] [Fintype κ] (R : ι → κ → ℝ) (y : κ → ℝ) : ι :=
  Classical.choose (exists_bestRow R y)

/-- A pure best response of the column player to `x` (a maximiser of `j ↦ (xᵀ C)_j`). -/
noncomputable def bestCol [Fintype ι] [Fintype κ] [Nonempty κ] (C : ι → κ → ℝ) (x : ι → ℝ) : κ :=
  Classical.choose (exists_bestCol C x)

theorem bestRow_spec [Fintype ι] [Nonempty ι] [Fintype κ] (R : ι → κ → ℝ) (y : κ → ℝ) (i : ι) :
    mulVecAt R y i ≤ mulVecAt R y (bestRow R y) :=
  Classical.choose_spec (exists_bestRow R y) i

theorem bestCol_spec [Fintype ι] [Fintype κ] [Nonempty κ] (C : ι → κ → ℝ) (x : ι → ℝ) (j : κ) :
    vecMulAt x C j ≤ vecMulAt x C (bestCol C x) :=
  Classical.choose_spec (exists_bestCol C x) j

open Classical in
/-- The profile produced from `(x, y)` by the kite construction:
* `(x, y)` itself if both regrets are `≤ s`;
* otherwise, if the row regret `r1 = f1 R x y` exceeds `s`:
  `((s / r1) • x + (1 - s / r1) • e_i, y)` with `i = bestRow R y`;
* otherwise (then the column regret `r2 = f2 C x y` exceeds `s`):
  `(x, (s / r2) • y + (1 - s / r2) • e_j)` with `j = bestCol C x`. -/
noncomputable def kiteWitness [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (R C : ι → κ → ℝ) (s : ℝ) (x : ι → ℝ) (y : κ → ℝ) : (ι → ℝ) × (κ → ℝ) :=
  if f1 R x y ≤ s ∧ f2 C x y ≤ s then (x, y)
  else if s < f1 R x y then (mixv (s / f1 R x y) x (pureStrat (bestRow R y)), y)
  else (x, mixv (s / f2 C x y) y (pureStrat (bestCol C x)))

/-- **Kite mixing, explicit form.** Under the hypotheses of claim (a) — minus `s < 1/2`, which
is not needed — the explicitly constructed profile `kiteWitness R C s x y` is an
`s`-approximate Nash equilibrium. -/
theorem kite_mixing_explicit [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (R C : ι → κ → ℝ) (hR : IsPayoffMatrix R) (hC : IsPayoffMatrix C)
    (s : ℝ) (hs0 : 0 < s)
    (x : ι → ℝ) (y : κ → ℝ) (hx : IsMixed x) (hy : IsMixed y)
    (hK : InKite s (f1 R x y) (f2 C x y)) :
    IsApproxNash R C s (kiteWitness R C s x y).1 (kiteWitness R C s x y).2 := by
  obtain ⟨-, -, hK3, hK4⟩ := hK
  unfold kiteWitness
  split_ifs with h h1
  · exact ⟨hx, hy, h.1, h.2⟩
  · exact kite_row_mix R C hC hs0 hx hy (isMixed_pureStrat _)
      (fun i => by rw [bilin_pureStrat_left]; exact bestRow_spec R y i) h1 hK3
  · have h2 : s < f2 C x y := by
      by_contra hcon
      exact h ⟨not_lt.mp h1, not_lt.mp hcon⟩
    exact kite_col_mix R C hR hs0 hx hy (isMixed_pureStrat _)
      (fun j => by rw [bilin_pureStrat_right]; exact bestCol_spec C x j) h2 hK4

end Research
