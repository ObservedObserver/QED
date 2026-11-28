import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Rank lemmas behind the log-rank conjecture

`X`, `Y` are finite types, `M : Matrix X Y ℝ`, and `Matrix.rank` is the rank over `ℝ`.

* (a) `Research.partition_bound`
* (b) `Research.cover_bound_fails`
* (c) `Research.card_distinct_rows_le`
* (d) `Research.rank_splitting`
* (e) `Research.plus_one_needed`, `Research.rank_splitting_zero`,
      `Research.rank_splitting_zero_sharp`
-/

open Matrix Module Submodule

namespace Research

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ## Auxiliary facts -/

/-- Subadditivity of rank. -/
theorem rank_add_le' (M N : Matrix X Y ℝ) : (M + N).rank ≤ M.rank + N.rank := by
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [span_le]
  rintro _ ⟨y, rfl⟩
  have : (M + N).col y = M.col y + N.col y := rfl
  rw [this]
  exact add_mem (mem_sup_left (subset_span ⟨y, rfl⟩)) (mem_sup_right (subset_span ⟨y, rfl⟩))

/-- A matrix with a nonzero entry has positive rank. -/
theorem rank_pos_of_entry_ne_zero {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    {x : m} {y : n} (h : M x y ≠ 0) : 0 < M.rank := by
  rw [rank_eq_finrank_span_cols]
  by_contra h0
  have h1 : finrank ℝ (span ℝ (Set.range M.col)) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h1
  have h2 : M.col y ∈ span ℝ (Set.range M.col) := subset_span ⟨y, rfl⟩
  rw [h1, Submodule.mem_bot] at h2
  exact h (congrFun h2 x)

/-! ## (a) Partition bound -/

/-- (a), elementwise form, arbitrary finite index type. -/
theorem rank_le_of_partition {ι : Type*} [Fintype ι] (M : Matrix X Y ℝ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1)
    (A : ι → Set X) (B : ι → Set Y)
    (hcover : ∀ x y, M x y = 1 ↔ ∃ i, x ∈ A i ∧ y ∈ B i)
    (hdisj : ∀ i j x y, x ∈ A i → y ∈ B i → x ∈ A j → y ∈ B j → i = j) :
    M.rank ≤ Fintype.card ι := by
  classical
  rw [rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_)
    (finrank_range_le_card (R := ℝ) (fun i : ι => (A i).indicator (1 : X → ℝ)))
  rw [span_le]
  rintro _ ⟨y, rfl⟩
  have hcol : M.col y
      = ∑ i ∈ Finset.univ.filter (fun i => y ∈ B i), (A i).indicator (1 : X → ℝ) := by
    funext x
    rw [Finset.sum_apply]
    show M x y = _
    by_cases h : M x y = 1
    · obtain ⟨i, hi, hj⟩ := (hcover x y).1 h
      rw [Finset.sum_eq_single i]
      · simp [hi, h]
      · intro j hj' hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        have : x ∉ A j := fun hx => hne (hdisj j i x y hx hj' hi hj)
        simp [this]
      · intro hni
        simp [hj] at hni
    · have h0 : M x y = 0 := (hM x y).resolve_right h
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro j hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      have : x ∉ A j := fun hx => h ((hcover x y).2 ⟨j, hx, hj'⟩)
      simp [this]
  rw [hcol]
  exact Submodule.sum_mem _ (fun i _ => subset_span ⟨i, rfl⟩)

/-- **(a) Partition bound.** If the set of 1-entries of the 0/1 matrix `M` is the disjoint union
of `k` rectangles `A i ×ˢ B i`, then `rank M ≤ k`. -/
theorem partition_bound {k : ℕ} (M : Matrix X Y ℝ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1)
    (A : Fin k → Set X) (B : Fin k → Set Y)
    (hunion : {p : X × Y | M p.1 p.2 = 1} = ⋃ i, A i ×ˢ B i)
    (hdisj : Pairwise (fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j))) :
    M.rank ≤ k := by
  have h := rank_le_of_partition M hM A B ?_ ?_
  · simpa using h
  · intro x y
    have := Set.ext_iff.1 hunion (x, y)
    simpa using this
  · intro i j x y hxi hyi hxj hyj
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) (Set.mk_mem_prod hxi hyi) (Set.mk_mem_prod hxj hyj)

/-! ## (b) Covers: the bound fails -/

/-- The counterexample matrix for (b). -/
def Mb : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 1; 0, 1, 1]

/-- The two overlapping intervals `{0,1}` and `{1,2}`. -/
def Ab : Fin 2 → Set (Fin 3) := ![{0, 1}, {1, 2}]

theorem Mb_rank : Mb.rank = 3 := by
  have hdet : Mb.det = -1 := by
    simp [Mb, Matrix.det_fin_three]
  have hu : IsUnit Mb := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.2 (by norm_num)
  simpa using rank_of_isUnit Mb hu

/-- **(b)** The bound of (a) fails for covers: a 0/1 matrix of rank 3 whose 1-entries are
covered by (indeed, are exactly the union of) two 1-monochromatic rectangles. -/
theorem cover_bound_fails :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (A B : Fin 2 → Set (Fin 3)),
      (∀ x y, M x y = 0 ∨ M x y = 1) ∧
      (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, M x y = 1) ∧
      {p : Fin 3 × Fin 3 | M p.1 p.2 = 1} = ⋃ i, A i ×ˢ B i ∧
      ¬ M.rank ≤ 2 := by
  have hcov : ∀ x y, Mb x y = 1 ↔ ∃ i, x ∈ Ab i ∧ y ∈ Ab i := by
    intro x y
    rw [Fin.exists_fin_two]
    fin_cases x <;> fin_cases y <;> simp [Mb, Ab]
  refine ⟨Mb, Ab, Ab, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [Mb]
  · intro i x hx y hy
    exact (hcov x y).2 ⟨i, hx, hy⟩
  · ext ⟨x, y⟩
    simpa using hcov x y
  · rw [Mb_rank]
    norm_num

/-! ## (c) Distinct rows -/

omit [Fintype X] in
/-- **(c)** The number of distinct rows of a 0/1 matrix is at most `2 ^ rank M`. -/
theorem card_distinct_rows_le (M : Matrix X Y ℝ) (hM : ∀ x y, M x y = 0 ∨ M x y = 1) :
    (Set.range M.row).ncard ≤ 2 ^ M.rank := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (Set.range M.col)
  have hbfin : b.Finite := (Set.finite_range _).subset hbsub
  have : Finite b := hbfin.to_subtype
  have hcard : b.ncard = M.rank := by
    rw [rank_eq_finrank_span_cols, ← hbspan, finrank_span_set_eq_ncard hbli]
  have key : ∀ x x', (∀ c ∈ b, c x = c x') → M x = M x' := by
    intro x x' h
    let f : (X → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj x' : (X → ℝ) →ₗ[ℝ] ℝ)
    have hle : span ℝ (Set.range M.col) ≤ LinearMap.ker f := by
      rw [← hbspan, span_le]
      intro c hc
      have : c x - c x' = 0 := by rw [h c hc]; ring
      exact this
    funext y
    have h1 : M.col y ∈ LinearMap.ker f := hle (subset_span ⟨y, rfl⟩)
    have h2 : M x y - M x' y = 0 := h1
    linarith
  let g : Set.range M.row → (b → Bool) :=
    fun r c => decide ((c : X → ℝ) (Classical.choose r.2) = 1)
  have hg : Function.Injective g := by
    rintro ⟨r, hr⟩ ⟨r', hr'⟩ h
    have e1 : M (Classical.choose hr) = r := Classical.choose_spec hr
    have e2 : M (Classical.choose hr') = r' := Classical.choose_spec hr'
    apply Subtype.ext
    show r = r'
    rw [← e1, ← e2]
    apply key
    intro c hc
    have hc' := congrFun h ⟨c, hc⟩
    obtain ⟨y, rfl⟩ := hbsub hc
    have hiff : M (Classical.choose hr) y = 1 ↔ M (Classical.choose hr') y = 1 :=
      decide_eq_decide.1 hc'
    show M (Classical.choose hr) y = M (Classical.choose hr') y
    rcases hM (Classical.choose hr) y with h1 | h1 <;>
      rcases hM (Classical.choose hr') y with h2 | h2
    · rw [h1, h2]
    · rw [hiff.2 h2] at h1; norm_num at h1
    · rw [hiff.1 h1] at h2; norm_num at h2
    · rw [h1, h2]
  calc (Set.range M.row).ncard = Nat.card (Set.range M.row) := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card (b → Bool) := Nat.card_le_card_of_injective g hg
    _ = 2 ^ M.rank := by
        rw [Nat.card_fun, Nat.card_coe_set_eq, hcard]
        simp

/-! ## (d) Rank splitting -/

/-- Key lemma: if `M` vanishes on the "rectangle" `range f × range g'`, then the ranks of the
submatrices `M|_{f × g}` and `M|_{f' × g'}` add up to at most `rank M`. -/
theorem rank_add_rank_le_of_zero_block {m n m' n' : Type*} [Finite m] [Fintype n] [Finite m']
    [Fintype n'] (M : Matrix X Y ℝ) (f : m → X) (g : n → Y) (f' : m' → X) (g' : n' → Y)
    (h0 : ∀ i j, M (f i) (g' j) = 0) :
    (M.submatrix f g).rank + (M.submatrix f' g').rank ≤ M.rank := by
  let W : Submodule ℝ (X → ℝ) := span ℝ (Set.range M.col)
  let π : (X → ℝ) →ₗ[ℝ] (m → ℝ) := LinearMap.funLeft ℝ ℝ f
  let ρ : (X → ℝ) →ₗ[ℝ] (m' → ℝ) := LinearMap.funLeft ℝ ℝ f'
  let φ : W →ₗ[ℝ] (m → ℝ) := π.domRestrict W
  have hsum : finrank ℝ (LinearMap.range φ) + finrank ℝ (LinearMap.ker φ) = finrank ℝ W :=
    LinearMap.finrank_range_add_finrank_ker φ
  have h1 : (M.submatrix f g).rank ≤ finrank ℝ (LinearMap.range φ) := by
    rw [rank_eq_finrank_span_cols, LinearMap.range_domRestrict]
    apply Submodule.finrank_mono
    rw [span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨M.col (g j), subset_span ⟨g j, rfl⟩, rfl⟩
  have h2 : (M.submatrix f' g').rank ≤ finrank ℝ (LinearMap.ker φ) := by
    let U : Submodule ℝ (X → ℝ) := span ℝ (Set.range fun j => M.col (g' j))
    have hU : span ℝ (Set.range (M.submatrix f' g').col) ≤ U.map ρ := by
      rw [span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨M.col (g' j), subset_span ⟨j, rfl⟩, rfl⟩
    have hU2 : U ≤ (LinearMap.ker φ).map W.subtype := by
      rw [span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨M.col (g' j), subset_span ⟨g' j, rfl⟩⟩, ?_, rfl⟩
      show φ _ = 0
      funext i
      exact h0 i j
    rw [rank_eq_finrank_span_cols]
    calc finrank ℝ (span ℝ (Set.range (M.submatrix f' g').col))
        ≤ finrank ℝ (U.map ρ) := Submodule.finrank_mono hU
      _ ≤ finrank ℝ U := Submodule.finrank_map_le ρ U
      _ ≤ finrank ℝ ((LinearMap.ker φ).map W.subtype) := Submodule.finrank_mono hU2
      _ ≤ finrank ℝ (LinearMap.ker φ) := Submodule.finrank_map_le _ _
  rw [rank_eq_finrank_span_cols M]
  show _ ≤ finrank ℝ W
  omega

/-- The submatrix `M|_{A × B}` with rows `A` and columns `B`. -/
abbrev restrict (M : Matrix X Y ℝ) (A : Finset X) (B : Finset Y) :
    Matrix {x // x ∈ A} {y // y ∈ B} ℝ :=
  M.submatrix Subtype.val Subtype.val

/-- (d) for an arbitrary real matrix that is constant on `A × B`. -/
theorem rank_splitting_of_const [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℝ)
    (A : Finset X) (B : Finset Y) (c : ℝ) (hmono : ∀ x ∈ A, ∀ y ∈ B, M x y = c) :
    (restrict M A Bᶜ).rank + (restrict M Aᶜ B).rank ≤ M.rank + 1 := by
  let u : X → ℝ := fun x => if x ∈ A then -c else 0
  let v : Y → ℝ := fun y => if y ∈ B then 1 else 0
  let M' : Matrix X Y ℝ := M + vecMulVec u v
  have hr : M'.rank ≤ M.rank + 1 :=
    (rank_add_le' _ _).trans (Nat.add_le_add_left (rank_vecMulVec_le u v) _)
  have h0 : ∀ (i : {x // x ∈ A}) (j : {y // y ∈ B}), M' i.1 j.1 = 0 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp [M', u, v, vecMulVec_apply, hx, hy, hmono x hx y hy]
  have hP : restrict M' A Bᶜ = restrict M A Bᶜ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have : y ∉ B := Finset.mem_compl.1 hy
    simp [restrict, M', u, v, vecMulVec_apply, this]
  have hQ : restrict M' Aᶜ B = restrict M Aᶜ B := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have : x ∉ A := Finset.mem_compl.1 hx
    simp [restrict, M', u, v, vecMulVec_apply, this]
  have h := rank_add_rank_le_of_zero_block M' (Subtype.val : {x // x ∈ A} → X)
    (Subtype.val : {y // y ∈ Bᶜ} → Y) (Subtype.val : {x // x ∈ Aᶜ} → X)
    (Subtype.val : {y // y ∈ B} → Y) h0
  change (restrict M' A Bᶜ).rank + (restrict M' Aᶜ B).rank ≤ M'.rank at h
  rw [hP, hQ] at h
  omega

/-- **(d) Rank splitting.** For a 0/1 matrix `M` and a nonempty `c`-monochromatic rectangle
`A × B` (`c ∈ {0,1}`), `rank M|_{A×Bᶜ} + rank M|_{Aᶜ×B} ≤ rank M + 1`. -/
theorem rank_splitting [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℝ)
    (_hM : ∀ x y, M x y = 0 ∨ M x y = 1) (A : Finset X) (B : Finset Y)
    (_hA : A.Nonempty) (_hB : B.Nonempty) (c : ℝ) (_hc : c = 0 ∨ c = 1)
    (hmono : ∀ x ∈ A, ∀ y ∈ B, M x y = c) :
    (restrict M A Bᶜ).rank + (restrict M Aᶜ B).rank ≤ M.rank + 1 :=
  rank_splitting_of_const M A B c hmono

/-! ## (e) The `+1` is needed in general, but not for 0-monochromatic rectangles -/

/-- **(e), positive part.** For a 0-monochromatic rectangle `A × B` (of any real matrix) the
`+1` can be dropped: `rank M|_{A×Bᶜ} + rank M|_{Aᶜ×B} ≤ rank M`. -/
theorem rank_splitting_zero [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℝ)
    (A : Finset X) (B : Finset Y) (hmono : ∀ x ∈ A, ∀ y ∈ B, M x y = 0) :
    (restrict M A Bᶜ).rank + (restrict M Aᶜ B).rank ≤ M.rank :=
  rank_add_rank_le_of_zero_block M (Subtype.val : {x // x ∈ A} → X)
    (Subtype.val : {y // y ∈ Bᶜ} → Y) (Subtype.val : {x // x ∈ Aᶜ} → X)
    (Subtype.val : {y // y ∈ B} → Y) (fun i j => hmono i.1 i.2 j.1 j.2)

/-- **(e), negative part.** The `+1` in (d) cannot be dropped: for the all-ones `2 × 2` matrix
and the 1-monochromatic rectangle `{0} × {0}` the bound of (d) holds with equality
(so `rank + rank ≤ rank M` fails). -/
theorem plus_one_needed :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (A B : Finset (Fin 2)),
      (∀ x y, M x y = 0 ∨ M x y = 1) ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, ∀ y ∈ B, M x y = 1) ∧
      (restrict M A Bᶜ).rank + (restrict M Aᶜ B).rank = M.rank + 1 ∧
      ¬ (restrict M A Bᶜ).rank + (restrict M Aᶜ B).rank ≤ M.rank := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec (fun _ => 1) (fun _ => 1)
  have hent : ∀ x y, M x y = 1 := fun x y => by simp [M, vecMulVec_apply]
  have hM1 : M.rank ≤ 1 := rank_vecMulVec_le _ _
  have hP : 0 < (restrict M {0} ({0} : Finset (Fin 2))ᶜ).rank :=
    rank_pos_of_entry_ne_zero _ (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩)
      (by show M 0 1 ≠ 0; rw [hent]; norm_num)
  have hQ : 0 < (restrict M ({0} : Finset (Fin 2))ᶜ {0}).rank :=
    rank_pos_of_entry_ne_zero _ (x := ⟨1, by decide⟩) (y := ⟨0, by decide⟩)
      (by show M 1 0 ≠ 0; rw [hent]; norm_num)
  have hd := rank_splitting_of_const M {0} {0} 1 (fun x _ y _ => hent x y)
  refine ⟨M, {0}, {0}, fun x y => Or.inr (hent x y), by simp, by simp,
    fun x _ y _ => hent x y, ?_, ?_⟩ <;> omega

/-- **(e), sharpness of the 0-monochromatic bound.** For `M = [[0,1],[1,0]]` and the
0-monochromatic rectangle `{0} × {0}`, equality holds in `rank_splitting_zero`, so that bound
cannot be improved to `≤ rank M - 1`. -/
theorem rank_splitting_zero_sharp :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (A B : Finset (Fin 2)),
      (∀ x y, M x y = 0 ∨ M x y = 1) ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, ∀ y ∈ B, M x y = 0) ∧
      (restrict M A Bᶜ).rank + (restrict M Aᶜ B).rank = M.rank := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hM2 : M.rank ≤ 2 := rank_le_width M
  have hP : 0 < (restrict M {0} ({0} : Finset (Fin 2))ᶜ).rank :=
    rank_pos_of_entry_ne_zero _ (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩)
      (by show M 0 1 ≠ 0; simp [M])
  have hQ : 0 < (restrict M ({0} : Finset (Fin 2))ᶜ {0}).rank :=
    rank_pos_of_entry_ne_zero _ (x := ⟨1, by decide⟩) (y := ⟨0, by decide⟩)
      (by show M 1 0 ≠ 0; simp [M])
  have hmono : ∀ x ∈ ({0} : Finset (Fin 2)), ∀ y ∈ ({0} : Finset (Fin 2)), M x y = 0 := by
    intro x hx y hy
    rw [Finset.mem_singleton] at hx hy
    subst hx; subst hy
    simp [M]
  have hd := rank_splitting_zero M {0} {0} hmono
  refine ⟨M, {0}, {0}, ?_, by simp, by simp, hmono, by omega⟩
  intro x y
  fin_cases x <;> fin_cases y <;> simp [M]

end Research
