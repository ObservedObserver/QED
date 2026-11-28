# The kite lemma for approximate Nash equilibria — single-shot answer

Status: written in one pass with no compiler, no search and no iteration (per the rules of this
run). The Lean file below has **not** been compiled; it is written defensively (elementary, stable
Mathlib lemmas; a few `first | … | …` fallbacks where a lemma's argument explicitness may differ).

## Part 1. Natural-language proofs

Notation. For a matrix A, a row strategy x and a column strategy y write
`A(x, y) = xᵀ A y`, `(A y)_i` for the row payoffs and `(xᵀ A)_j` for the column payoffs.
`e_b` is the pure strategy (unit vector) on index b.
`f1(x, y) = max_i (R y)_i − R(x, y)` and `f2(x, y) = max_j (xᵀ C)_j − C(x, y)`.

### (a) Kite mixing

Let s ∈ (0, 1/2), let (x, y) be a profile, and put r1 = f1(x, y), r2 = f2(x, y). Assume
(r1, r2) ∈ K_s, i.e.

    (K1)  (1 − s) r1 + s r2 ≤ s,        (K2)  s r1 + (1 − s) r2 ≤ s.

**Step 0 (one regret is already small).** At least one of r2 ≤ s, r1 ≤ s holds. Otherwise
r1 > s and r2 > s, so (1 − s) r1 + s r2 > (1 − s) s + s·s = s, contradicting (K1).

**Step 1 (a mixing parameter).** Suppose r2 ≤ s. Since s < 1/2, 1 − r2 > 0; define

    t = (s − r2) / (1 − r2).

Then 0 ≤ t (as r2 ≤ s), and 1 − t = (1 − s)/(1 − r2) ≥ 0, so t ≤ 1. Moreover

    (1 − t) r2 + t = r2 + t (1 − r2) = s,                                  (1)
    (1 − t) r1 = (1 − s) r1 / (1 − r2) ≤ s (1 − r2) / (1 − r2) = s,         (2)

where (2) uses (K1) in the form (1 − s) r1 ≤ s − s r2 = s (1 − r2).

**Step 2 (shift the row player towards a best response).** Still assuming r2 ≤ s, let b be a row
with (R y)_b = max_i (R y)_i (a best response to y), and set

    x′ = (1 − t) x + t e_b,   y′ = y.

x′ is a convex combination of two probability vectors, hence a probability vector.

*Row regret.* The row payoffs (R y)_i depend only on y, so the maximum M1 = max_i (R y)_i is
unchanged, and by bilinearity R(x′, y) = (1 − t) R(x, y) + t (R y)_b = (1 − t) R(x, y) + t M1.
Hence

    f1(x′, y) = M1 − (1 − t) R(x, y) − t M1 = (1 − t)(M1 − R(x, y)) = (1 − t) r1 ≤ s   by (2).

*Column regret.* For every column j, by linearity and C_{bj} ≤ 1,

    (x′ᵀ C)_j = (1 − t)(xᵀ C)_j + t C_{bj} ≤ (1 − t) M2 + t,   M2 = max_j (xᵀ C)_j,

using 1 − t ≥ 0 and t ≥ 0. Also C(x′, y) = (1 − t) C(x, y) + t (C y)_b ≥ (1 − t) C(x, y), because
(C y)_b ≥ 0 (entries of C and y are nonnegative) and t ≥ 0. Therefore

    f2(x′, y) ≤ (1 − t) M2 + t − (1 − t) C(x, y) = (1 − t) r2 + t = s   by (1).

So (x′, y) is an s-approximate Nash equilibrium.

**Step 3 (the symmetric case).** If instead r1 ≤ s, exchange the roles of the two players: apply
Step 1 to the pair (r2, r1) with (K2) (which reads (1 − s) r2 + s r1 ≤ s), obtaining t ∈ [0, 1] with
(1 − t) r2 ≤ s and (1 − t) r1 + t ≤ s. Take a column b with (xᵀ C)_b = max_j (xᵀ C)_j and set
x′ = x, y′ = (1 − t) y + t e_b. Exactly as in Step 2 (now using xᵀ C independent of y,
R_{ib} ≤ 1 and (xᵀ R)_b ≥ 0),

    f2(x, y′) = (1 − t) r2 ≤ s,      f1(x, y′) ≤ (1 − t) r1 + t ≤ s.

By Step 0 one of the two cases applies, which proves (a). ∎

Remarks. Only s < 1 and the entries of R, C lying in [0, 1] are used; the nonnegativity
conditions r1, r2 ≥ 0 in the definition of K_s hold automatically for regrets and are not needed.
Geometrically, K_s is exactly the set of regret pairs from which one such mixing step lands in
the square [0, s]².

### (b) Welfare cap

Let r ∈ (0, 1/2), X, Y ∈ [0, 1], a = 1 − X ≥ 0, b = 1 − Y ≥ 0, and assume
max{(1 − r) a + r b, r a + (1 − r) b} > r. Since 1 − 2r > 0 and a, b ≥ 0,

    (1 − r)(a + b) = [(1 − r) a + r b] + (1 − 2r) b ≥ (1 − r) a + r b,
    (1 − r)(a + b) = [r a + (1 − r) b] + (1 − 2r) a ≥ r a + (1 − r) b.

So (1 − r)(a + b) is at least the maximum, hence (1 − r)(a + b) > r. Dividing by 1 − r > 0:
a + b > r/(1 − r), i.e. X + Y = 2 − (a + b) < 2 − r/(1 − r). (For r = 1/5: X + Y < 7/4.) ∎

### (c) Sharpness

Let r ∈ (0, 1/2), ε > 0, c = r/(1 − r). Since r < 1/2, 0 < c < 1. Put

    β = min{1, c + ε/2},   X = 1,   Y = 1 − β.

Then c < β ≤ 1 (both 1 and c + ε/2 exceed c), so X, Y ∈ [0, 1]. The second term in the maximum
is r(1 − X) + (1 − r)(1 − Y) = (1 − r) β > (1 − r) c = r, so the hypothesis of (b) holds. Finally
X + Y = 2 − β ≥ 2 − c − ε/2 > 2 − r/(1 − r) − ε. Hence no constant smaller than
2 − r/(1 − r) works in (b). ∎

## Part 2. Lean 4 + Mathlib formalization

Modelling choices (all in namespace `KiteLemma`):

* Index sets are arbitrary finite nonempty types `ι`, `κ` (the m, n ≥ 1 of the statement);
  `kite_mixing_fin` specializes to `Fin (m+1)`, `Fin (n+1)`.
* `IsMixed p` : `p` is a probability vector (same condition as Mathlib's `stdSimplex ℝ _`).
* `rowPayoff A y i = ∑ j, A i j * y j` is `(A y)_i`; `colPayoff A x j = ∑ i, x i * A i j` is
  `(xᵀ A)_j`; `bil A x y = ∑ i, x i * (A y)_i` is `xᵀ A y`.
* `rowRegret R x y`, `colRegret C x y` are f1, f2, with the max taken as `Finset.sup'` over
  `Finset.univ`.
* `InKite s r1 r2` is `(r1, r2) ∈ K_s`; `IsApproxNash s R C x y` requires both strategies mixed and
  both regrets `≤ s`.
* Main statements: `kite_mixing` (a), `welfare_cap` (b), `welfare_cap_sharp` (c).

```lean
import Mathlib

set_option linter.unusedVariables false

noncomputable section

namespace KiteLemma

/-! ## Elementary real-arithmetic lemmas -/

theorem real_aux1 {M B f t : ℝ} (ht0 : 0 ≤ t) (hb : M ≤ f) :
    M - ((1 - t) * B + t * f) ≤ (1 - t) * (M - B) := by
  have p : 0 ≤ t * (f - M) := mul_nonneg ht0 (sub_nonneg.mpr hb)
  have e : (1 - t) * (M - B) - (M - ((1 - t) * B + t * f)) = t * (f - M) := by ring
  linarith

theorem real_aux2 {t a M c : ℝ} (h1t : 0 ≤ 1 - t) (ht0 : 0 ≤ t) (h1 : a ≤ M) (h2 : c ≤ 1) :
    (1 - t) * a + t * c ≤ (1 - t) * M + t := by
  have p1 : 0 ≤ (1 - t) * (M - a) := mul_nonneg h1t (sub_nonneg.mpr h1)
  have p2 : 0 ≤ t * (1 - c) := mul_nonneg ht0 (sub_nonneg.mpr h2)
  have e : (1 - t) * M + t - ((1 - t) * a + t * c) = (1 - t) * (M - a) + t * (1 - c) := by ring
  linarith

theorem real_aux3 {S' S B ρ t : ℝ} (ht0 : 0 ≤ t) (hsup : S' ≤ (1 - t) * S + t) (hrow : 0 ≤ ρ) :
    S' - ((1 - t) * B + t * ρ) ≤ (1 - t) * (S - B) + t := by
  have p : 0 ≤ t * ρ := mul_nonneg ht0 hrow
  have e : (1 - t) * (S - B) + t - (S' - ((1 - t) * B + t * ρ))
      = ((1 - t) * S + t - S') + t * ρ := by ring
  linarith

/-- In the kite, at least one of the two regrets is already at most `s`. -/
theorem kite_cases {s r1 r2 : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2)
    (h3 : (1 - s) * r1 + s * r2 ≤ s) : r2 ≤ s ∨ r1 ≤ s := by
  rcases le_total r2 s with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    by_contra hc
    have hc' : s < r1 := not_le.mp hc
    have h1s : 0 < 1 - s := by linarith
    have p1 : 0 < (1 - s) * (r1 - s) := mul_pos h1s (sub_pos.mpr hc')
    have p2 : 0 ≤ s * (r2 - s) := mul_nonneg hs0.le (sub_nonneg.mpr h)
    have e : (1 - s) * r1 + s * r2 - s = (1 - s) * (r1 - s) + s * (r2 - s) := by ring
    linarith

/-- The mixing parameter `t = (s - r2) / (1 - r2)`. -/
theorem mix_param {s r1 r2 : ℝ} (hs : s < 1 / 2) (h2s : r2 ≤ s)
    (hk : (1 - s) * r1 + s * r2 ≤ s) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * r1 ≤ s ∧ (1 - t) * r2 + t ≤ s := by
  have hd : 0 < 1 - r2 := by linarith
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 < u ∧ (1 - r2) * u = 1 :=
    ⟨(1 - r2)⁻¹, inv_pos.mpr hd, mul_inv_cancel₀ hd.ne'⟩
  have hsr : 0 ≤ s - r2 := by linarith
  have h1s : 0 ≤ 1 - s := by linarith
  refine ⟨(s - r2) * u, mul_nonneg hsr hu0.le, ?_, ?_, ?_⟩
  · have p : 0 ≤ (1 - s) * u := mul_nonneg h1s hu0.le
    have e : 1 - (s - r2) * u = (1 - s) * u := by linear_combination (-1 : ℝ) * hu
    linarith
  · have h : (1 - s) * r1 ≤ s * (1 - r2) := by
      have e0 : s * (1 - r2) = s - s * r2 := by ring
      rw [e0]
      linarith
    have p : 0 ≤ u * (s * (1 - r2) - (1 - s) * r1) :=
      mul_nonneg hu0.le (sub_nonneg.mpr h)
    have e : s - (1 - (s - r2) * u) * r1 = u * (s * (1 - r2) - (1 - s) * r1) := by
      linear_combination (r1 - s) * hu
    linarith
  · have e : (1 - (s - r2) * u) * r2 + (s - r2) * u = s := by
      linear_combination (s - r2) * hu
    exact le_of_eq e

/-! ## Part (b): the welfare cap -/

/-- **(b) Welfare cap.** -/
theorem welfare_cap {r X Y : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (h : max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y)) > r) :
    X + Y < 2 - r / (1 - r) := by
  have hd : 0 < 1 - r := by linarith
  have h12 : 0 ≤ 1 - 2 * r := by linarith
  obtain ⟨u, hu0, hu, hdiv⟩ : ∃ u : ℝ, 0 < u ∧ (1 - r) * u = 1 ∧ r / (1 - r) = r * u :=
    ⟨(1 - r)⁻¹, inv_pos.mpr hd, mul_inv_cancel₀ hd.ne', div_eq_mul_inv r (1 - r)⟩
  have key : r < (1 - r) * (2 - X - Y) := by
    rcases lt_max_iff.mp h with h' | h'
    · have p : 0 ≤ (1 - 2 * r) * (1 - Y) := mul_nonneg h12 (sub_nonneg.mpr hY1)
      have e : (1 - r) * (2 - X - Y)
          = ((1 - r) * (1 - X) + r * (1 - Y)) + (1 - 2 * r) * (1 - Y) := by ring
      rw [e]
      linarith
    · have p : 0 ≤ (1 - 2 * r) * (1 - X) := mul_nonneg h12 (sub_nonneg.mpr hX1)
      have e : (1 - r) * (2 - X - Y)
          = (r * (1 - X) + (1 - r) * (1 - Y)) + (1 - 2 * r) * (1 - X) := by ring
      rw [e]
      linarith
  have hp : 0 < ((1 - r) * (2 - X - Y) - r) * u := mul_pos (sub_pos.mpr key) hu0
  have e2 : ((1 - r) * (2 - X - Y) - r) * u = 2 - r * u - (X + Y) := by
    linear_combination (2 - X - Y) * hu
  rw [e2] at hp
  first
    | (rw [hdiv]; linarith)
    | linarith

/-! ## Part (c): sharpness of the welfare cap -/

/-- **(c) Sharpness.** -/
theorem welfare_cap_sharp {r ε : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (hε : 0 < ε) :
    ∃ X Y : ℝ, 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧
      max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y)) > r ∧
      X + Y > 2 - r / (1 - r) - ε := by
  have hd : 0 < 1 - r := by linarith
  have h12 : 0 < 1 - 2 * r := by linarith
  obtain ⟨u, hu0, hu, hdiv⟩ : ∃ u : ℝ, 0 < u ∧ (1 - r) * u = 1 ∧ r / (1 - r) = r * u :=
    ⟨(1 - r)⁻¹, inv_pos.mpr hd, mul_inv_cancel₀ hd.ne', div_eq_mul_inv r (1 - r)⟩
  have hc0 : 0 < r * u := mul_pos hr0 hu0
  have hc1 : r * u < 1 := by
    have p : 0 < (1 - 2 * r) * u := mul_pos h12 hu0
    have e : (1 - 2 * r) * u = 1 - r * u := by linear_combination hu
    rw [e] at p
    linarith
  have hc2 : r * u < r * u + ε / 2 := by linarith
  obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b : ℝ, b ≤ 1 ∧ b ≤ r * u + ε / 2 ∧ r * u < b :=
    ⟨min 1 (r * u + ε / 2), min_le_left _ _, min_le_right _ _, lt_min hc1 hc2⟩
  have hq : 0 < (1 - r) * (b - r * u) := mul_pos hd (sub_pos.mpr hb3)
  have e3 : (1 - r) * (b - r * u) = (1 - r) * b - r := by linear_combination (-r) * hu
  rw [e3] at hq
  have hY0 : (0 : ℝ) ≤ 1 - b := by linarith
  have hY1 : 1 - b ≤ (1 : ℝ) := by linarith
  refine ⟨1, 1 - b, zero_le_one, le_refl 1, hY0, hY1, ?_, ?_⟩
  · refine lt_max_iff.mpr (Or.inr ?_)
    have e4 : r * (1 - 1) + (1 - r) * (1 - (1 - b)) = (1 - r) * b := by ring
    linarith
  · first
      | (rw [hdiv]; linarith)
      | linarith

/-! ## Finite sums: pure strategies and linearity -/

open Classical in
/-- The pure strategy concentrated on `b` (the unit vector `e_b`). -/
def pureStrat {α : Type*} (b i : α) : ℝ := if i = b then 1 else 0

theorem pureStrat_self {α : Type*} (b : α) : pureStrat b b = 1 := by
  unfold pureStrat
  simp

theorem pureStrat_ne {α : Type*} {b i : α} (h : i ≠ b) : pureStrat b i = 0 := by
  unfold pureStrat
  simp [h]

theorem pureStrat_nonneg {α : Type*} (b i : α) : 0 ≤ pureStrat b i := by
  by_cases h : i = b
  · subst h
    exact le_trans zero_le_one (le_of_eq (pureStrat_self _).symm)
  · exact le_of_eq (pureStrat_ne h).symm

theorem sum_pureStrat {α : Type*} [Fintype α] (b : α) : ∑ i, pureStrat b i = 1 := by
  refine (Finset.sum_eq_single b ?_ ?_).trans ?_
  · intro i _ hib
    exact pureStrat_ne hib
  · intro h
    exact absurd (Finset.mem_univ b) h
  · exact pureStrat_self b

theorem sum_pureStrat_mul {α : Type*} [Fintype α] (b : α) (g : α → ℝ) :
    ∑ i, pureStrat b i * g i = g b := by
  refine (Finset.sum_eq_single b ?_ ?_).trans ?_
  · intro i _ hib
    show pureStrat b i * g i = 0
    rw [pureStrat_ne hib, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ b) h
  · show pureStrat b b * g b = g b
    rw [pureStrat_self, one_mul]

theorem sum_mul_pureStrat {α : Type*} [Fintype α] (b : α) (g : α → ℝ) :
    ∑ i, g i * pureStrat b i = g b := by
  refine (Finset.sum_eq_single b ?_ ?_).trans ?_
  · intro i _ hib
    show g i * pureStrat b i = 0
    rw [pureStrat_ne hib, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h
  · show g b * pureStrat b b = g b
    rw [pureStrat_self, mul_one]

theorem sum_lin_left {α : Type*} [Fintype α] (a c : ℝ) (x z g : α → ℝ) :
    ∑ i, (a * x i + c * z i) * g i = a * ∑ i, x i * g i + c * ∑ i, z i * g i := by
  calc ∑ i, (a * x i + c * z i) * g i
      = ∑ i, (a * (x i * g i) + c * (z i * g i)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i, a * (x i * g i) + ∑ i, c * (z i * g i) := Finset.sum_add_distrib
    _ = a * ∑ i, x i * g i + c * ∑ i, z i * g i := by
        rw [Finset.mul_sum, Finset.mul_sum]

theorem sum_lin_right {α : Type*} [Fintype α] (a c : ℝ) (y z g : α → ℝ) :
    ∑ i, g i * (a * y i + c * z i) = a * ∑ i, g i * y i + c * ∑ i, g i * z i := by
  calc ∑ i, g i * (a * y i + c * z i)
      = ∑ i, (a * (g i * y i) + c * (g i * z i)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i, a * (g i * y i) + ∑ i, c * (g i * z i) := Finset.sum_add_distrib
    _ = a * ∑ i, g i * y i + c * ∑ i, g i * z i := by
        rw [Finset.mul_sum, Finset.mul_sum]

/-! ## Maxima over a finite nonempty type -/

theorem sup'_le_of {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (h : ∀ a, f a ≤ c) : Finset.sup' Finset.univ Finset.univ_nonempty f ≤ c := by
  first
    | exact Finset.sup'_le _ _ (fun a _ => h a)
    | exact (Finset.sup'_le_iff _ _).mpr (fun a _ => h a)
    | exact Finset.sup'_le (fun a _ => h a)
    | exact Finset.sup'_le_iff.mpr (fun a _ => h a)

theorem le_sup'_of {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (a : α) :
    f a ≤ Finset.sup' Finset.univ Finset.univ_nonempty f := by
  first
    | exact Finset.le_sup' f (Finset.mem_univ a)
    | exact Finset.le_sup' (Finset.mem_univ a)
    | exact Finset.le_sup' _ (Finset.mem_univ a)

theorem exists_ge_sup' {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ b, Finset.sup' Finset.univ Finset.univ_nonempty f ≤ f b := by
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨b, sup'_le_of f (f b) (fun a => hb a (Finset.mem_univ a))⟩

/-! ## Bimatrix games -/

/-- `p` is a probability vector (a mixed strategy). -/
def IsMixed {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

theorem isMixed_pure {α : Type*} [Fintype α] (b : α) : IsMixed (pureStrat b) := by
  show (∀ a, 0 ≤ pureStrat b a) ∧ ∑ a, pureStrat b a = 1
  exact ⟨fun i => pureStrat_nonneg b i, sum_pureStrat b⟩

theorem isMixed_mix {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsMixed p) (hq : IsMixed q)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsMixed (fun a => (1 - t) * p a + t * q a) := by
  have hp' : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 := hp
  have hq' : (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1 := hq
  obtain ⟨hp0, hp1⟩ := hp'
  obtain ⟨hq0, hq1⟩ := hq'
  have h1t : 0 ≤ 1 - t := by linarith
  show (∀ a, 0 ≤ (1 - t) * p a + t * q a) ∧ ∑ a, ((1 - t) * p a + t * q a) = 1
  refine ⟨fun a => add_nonneg (mul_nonneg h1t (hp0 a)) (mul_nonneg ht0 (hq0 a)), ?_⟩
  have e : ∑ a, ((1 - t) * p a + t * q a) = (1 - t) * ∑ a, p a + t * ∑ a, q a := by
    calc ∑ a, ((1 - t) * p a + t * q a)
        = ∑ a, (1 - t) * p a + ∑ a, t * q a := Finset.sum_add_distrib
      _ = (1 - t) * ∑ a, p a + t * ∑ a, q a := by
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [e, hp1, hq1]
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `(A y)_i`: payoff of pure row `i` against the column strategy `y`. -/
def rowPayoff (A : Matrix ι κ ℝ) (y : κ → ℝ) (i : ι) : ℝ := ∑ j, A i j * y j

/-- `(xᵀ A)_j`: payoff of pure column `j` against the row strategy `x`. -/
def colPayoff (A : Matrix ι κ ℝ) (x : ι → ℝ) (j : κ) : ℝ := ∑ i, x i * A i j

/-- The bilinear form `xᵀ A y`. -/
def bil (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ := ∑ i, x i * rowPayoff A y i

/-- Row player's regret `f1(x, y) = max_i (R y)_i − xᵀ R y`. -/
def rowRegret [Nonempty ι] (R : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (rowPayoff R y) - bil R x y

/-- Column player's regret `f2(x, y) = max_j (xᵀ C)_j − xᵀ C y`. -/
def colRegret [Nonempty κ] (C : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (colPayoff C x) - bil C x y

/-- `(x, y)` is an `s`-approximate Nash equilibrium of the bimatrix game `(R, C)`. -/
def IsApproxNash [Nonempty ι] [Nonempty κ] (s : ℝ) (R C : Matrix ι κ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  IsMixed x ∧ IsMixed y ∧ rowRegret R x y ≤ s ∧ colRegret C x y ≤ s

/-- `(r1, r2)` lies in the `s`-kite `K_s`. -/
def InKite (s r1 r2 : ℝ) : Prop :=
  0 ≤ r1 ∧ 0 ≤ r2 ∧ (1 - s) * r1 + s * r2 ≤ s ∧ s * r1 + (1 - s) * r2 ≤ s

theorem bil_eq_col (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bil A x y = ∑ j, colPayoff A x j * y j := by
  show ∑ i, x i * ∑ j, A i j * y j = ∑ j, (∑ i, x i * A i j) * y j
  calc ∑ i, x i * ∑ j, A i j * y j
      = ∑ i, ∑ j, x i * A i j * y j := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = ∑ j, ∑ i, x i * A i j * y j := Finset.sum_comm
    _ = ∑ j, (∑ i, x i * A i j) * y j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]

theorem bil_mix_left (A : Matrix ι κ ℝ) (a c : ℝ) (x z : ι → ℝ) (y : κ → ℝ) :
    bil A (fun i => a * x i + c * z i) y = a * bil A x y + c * bil A z y :=
  sum_lin_left a c x z (rowPayoff A y)

theorem bil_pure_left (A : Matrix ι κ ℝ) (b : ι) (y : κ → ℝ) :
    bil A (pureStrat b) y = rowPayoff A y b :=
  sum_pureStrat_mul b (rowPayoff A y)

theorem colPayoff_mix (A : Matrix ι κ ℝ) (a c : ℝ) (x z : ι → ℝ) (j : κ) :
    colPayoff A (fun i => a * x i + c * z i) j = a * colPayoff A x j + c * colPayoff A z j :=
  sum_lin_left a c x z (fun i => A i j)

theorem colPayoff_pure (A : Matrix ι κ ℝ) (b : ι) (j : κ) :
    colPayoff A (pureStrat b) j = A b j :=
  sum_pureStrat_mul b (fun i => A i j)

theorem bil_mix_right (A : Matrix ι κ ℝ) (a c : ℝ) (x : ι → ℝ) (y z : κ → ℝ) :
    bil A x (fun j => a * y j + c * z j) = a * bil A x y + c * bil A x z := by
  rw [bil_eq_col A x (fun j => a * y j + c * z j), bil_eq_col A x y, bil_eq_col A x z]
  exact sum_lin_right a c y z (colPayoff A x)

theorem bil_pure_right (A : Matrix ι κ ℝ) (x : ι → ℝ) (b : κ) :
    bil A x (pureStrat b) = colPayoff A x b := by
  rw [bil_eq_col A x (pureStrat b)]
  exact sum_mul_pureStrat b (colPayoff A x)

theorem rowPayoff_mix (A : Matrix ι κ ℝ) (a c : ℝ) (y z : κ → ℝ) (i : ι) :
    rowPayoff A (fun j => a * y j + c * z j) i = a * rowPayoff A y i + c * rowPayoff A z i :=
  sum_lin_right a c y z (fun j => A i j)

theorem rowPayoff_pure (A : Matrix ι κ ℝ) (b : κ) (i : ι) :
    rowPayoff A (pureStrat b) i = A i b :=
  sum_mul_pureStrat b (fun j => A i j)

/-! ### Mixing the row player towards a best response -/

theorem rowRegret_mix_left [Nonempty ι] (R : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) (b : ι)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hb : Finset.sup' Finset.univ Finset.univ_nonempty (rowPayoff R y) ≤ rowPayoff R y b) :
    rowRegret R (fun i => (1 - t) * x i + t * pureStrat b i) y
      ≤ (1 - t) * rowRegret R x y := by
  have e1 : bil R (fun i => (1 - t) * x i + t * pureStrat b i) y
      = (1 - t) * bil R x y + t * rowPayoff R y b := by
    rw [bil_mix_left R (1 - t) t x (pureStrat b) y, bil_pure_left R b y]
  unfold rowRegret
  rw [e1]
  exact real_aux1 ht0 hb

theorem colRegret_mix_left [Nonempty κ] (C : Matrix ι κ ℝ)
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : ι → ℝ) (y : κ → ℝ) (hy : IsMixed y) (b : ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    colRegret C (fun i => (1 - t) * x i + t * pureStrat b i) y
      ≤ (1 - t) * colRegret C x y + t := by
  have hy' : (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 := hy
  have hy0 : ∀ j, 0 ≤ y j := hy'.1
  have h1t : 0 ≤ 1 - t := by linarith
  have e1 : bil C (fun i => (1 - t) * x i + t * pureStrat b i) y
      = (1 - t) * bil C x y + t * rowPayoff C y b := by
    rw [bil_mix_left C (1 - t) t x (pureStrat b) y, bil_pure_left C b y]
  have hrow : 0 ≤ rowPayoff C y b := by
    show 0 ≤ ∑ j, C b j * y j
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hC b j).1 (hy0 j))
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
        (colPayoff C (fun i => (1 - t) * x i + t * pureStrat b i))
      ≤ (1 - t) * Finset.sup' Finset.univ Finset.univ_nonempty (colPayoff C x) + t := by
    refine sup'_le_of _ _ (fun j => ?_)
    rw [colPayoff_mix C (1 - t) t x (pureStrat b) j, colPayoff_pure C b j]
    exact real_aux2 h1t ht0 (le_sup'_of (colPayoff C x) j) (hC b j).2
  unfold colRegret
  rw [e1]
  exact real_aux3 ht0 hsup hrow

/-! ### Mixing the column player towards a best response -/

theorem colRegret_mix_right [Nonempty κ] (C : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) (b : κ)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hb : Finset.sup' Finset.univ Finset.univ_nonempty (colPayoff C x) ≤ colPayoff C x b) :
    colRegret C x (fun j => (1 - t) * y j + t * pureStrat b j)
      ≤ (1 - t) * colRegret C x y := by
  have e1 : bil C x (fun j => (1 - t) * y j + t * pureStrat b j)
      = (1 - t) * bil C x y + t * colPayoff C x b := by
    rw [bil_mix_right C (1 - t) t x y (pureStrat b), bil_pure_right C x b]
  unfold colRegret
  rw [e1]
  exact real_aux1 ht0 hb

theorem rowRegret_mix_right [Nonempty ι] (R : Matrix ι κ ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1)
    (x : ι → ℝ) (y : κ → ℝ) (hx : IsMixed x) (b : κ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rowRegret R x (fun j => (1 - t) * y j + t * pureStrat b j)
      ≤ (1 - t) * rowRegret R x y + t := by
  have hx' : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := hx
  have hx0 : ∀ i, 0 ≤ x i := hx'.1
  have h1t : 0 ≤ 1 - t := by linarith
  have e1 : bil R x (fun j => (1 - t) * y j + t * pureStrat b j)
      = (1 - t) * bil R x y + t * colPayoff R x b := by
    rw [bil_mix_right R (1 - t) t x y (pureStrat b), bil_pure_right R x b]
  have hcol : 0 ≤ colPayoff R x b := by
    show 0 ≤ ∑ i, x i * R i b
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx0 i) (hR i b).1)
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
        (rowPayoff R (fun j => (1 - t) * y j + t * pureStrat b j))
      ≤ (1 - t) * Finset.sup' Finset.univ Finset.univ_nonempty (rowPayoff R y) + t := by
    refine sup'_le_of _ _ (fun i => ?_)
    rw [rowPayoff_mix R (1 - t) t y (pureStrat b) i, rowPayoff_pure R b i]
    exact real_aux2 h1t ht0 (le_sup'_of (rowPayoff R y) i) (hR i b).2
  unfold rowRegret
  rw [e1]
  exact real_aux3 ht0 hsup hcol

/-! ## Part (a): kite mixing -/

/-- **(a) Kite mixing.** If the regret pair of a profile `(x, y)` of a bimatrix game with
payoffs in `[0, 1]` lies in the `s`-kite, `0 < s < 1/2`, then the game has an `s`-approximate
Nash equilibrium. -/
theorem kite_mixing [Nonempty ι] [Nonempty κ] {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2)
    (R C : Matrix ι κ ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : ι → ℝ) (y : κ → ℝ) (hx : IsMixed x) (hy : IsMixed y)
    (hK : InKite s (rowRegret R x y) (colRegret C x y)) :
    ∃ (x' : ι → ℝ) (y' : κ → ℝ), IsApproxNash s R C x' y' := by
  obtain ⟨_, _, h3, h4⟩ :
      0 ≤ rowRegret R x y ∧ 0 ≤ colRegret C x y ∧
      (1 - s) * rowRegret R x y + s * colRegret C x y ≤ s ∧
      s * rowRegret R x y + (1 - s) * colRegret C x y ≤ s := hK
  rcases kite_cases hs0 hs h3 with h2s | h1s
  · -- the column regret is at most `s`: shift the row player towards a best response
    obtain ⟨t, ht0, ht1, hA, hB⟩ := mix_param hs h2s h3
    obtain ⟨b, hb⟩ := exists_ge_sup' (rowPayoff R y)
    refine ⟨fun i => (1 - t) * x i + t * pureStrat b i, y, ?_⟩
    unfold IsApproxNash
    refine ⟨isMixed_mix hx (isMixed_pure b) ht0 ht1, hy, ?_, ?_⟩
    · exact le_trans (rowRegret_mix_left R x y b ht0 hb) hA
    · exact le_trans (colRegret_mix_left C hC x y hy b ht0 ht1) hB
  · -- the row regret is at most `s`: shift the column player towards a best response
    have h4' : (1 - s) * colRegret C x y + s * rowRegret R x y ≤ s := by linarith
    obtain ⟨t, ht0, ht1, hA, hB⟩ := mix_param hs h1s h4'
    obtain ⟨b, hb⟩ := exists_ge_sup' (colPayoff C x)
    refine ⟨x, fun j => (1 - t) * y j + t * pureStrat b j, ?_⟩
    unfold IsApproxNash
    refine ⟨hx, isMixed_mix hy (isMixed_pure b) ht0 ht1, ?_, ?_⟩
    · exact le_trans (rowRegret_mix_right R hR x y hx b ht0 ht1) hB
    · exact le_trans (colRegret_mix_right C x y b ht0 hb) hA

/-- (a) for concrete `(m+1) × (n+1)` matrices, i.e. arbitrary positive dimensions. -/
theorem kite_mixing_fin (m n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2)
    (R C : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin (m + 1) → ℝ) (y : Fin (n + 1) → ℝ) (hx : IsMixed x) (hy : IsMixed y)
    (hK : InKite s (rowRegret R x y) (colRegret C x y)) :
    ∃ (x' : Fin (m + 1) → ℝ) (y' : Fin (n + 1) → ℝ), IsApproxNash s R C x' y' :=
  kite_mixing hs0 hs R C hR hC x y hx hy hK

end KiteLemma

end

#print axioms KiteLemma.kite_mixing
#print axioms KiteLemma.kite_mixing_fin
#print axioms KiteLemma.welfare_cap
#print axioms KiteLemma.welfare_cap_sharp
```

## Honest disclosure

* Nothing above was compiled or tested (forbidden in this run). The most likely failure points
  are tactic-level details (`rw` matching, the exact explicitness of `Finset.sup'_le` /
  `Finset.le_sup'`, `linarith` on goals with products), not the mathematics.
* The formal statements deviate from the prose only in presentation: index sets are arbitrary
  finite nonempty types (with a `Fin (m+1)` × `Fin (n+1)` corollary), and the kite is a predicate
  on the two regrets rather than a subset of ℝ².
