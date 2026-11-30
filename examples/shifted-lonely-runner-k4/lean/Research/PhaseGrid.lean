import Mathlib.Tactic

namespace Research

private theorem sub_le_int_iff {x y : ℝ} {a b k : ℤ} {f g : ℝ}
    (hx : x = (a : ℝ) + f) (hy : y = (b : ℝ) + g)
    (hf : 0 ≤ f) (hf' : f < 1) (hg : 0 ≤ g) (hg' : g < 1) :
    x - y ≤ (k : ℝ) ↔ a - b < k ∨ (a - b = k ∧ f ≤ g) := by
  rcases lt_trichotomy (a - b) k with h | h | h
  · have hz : a - b + 1 ≤ k := by omega
    have hcast : (a : ℝ) - (b : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hz
    simp only [h, true_or, iff_true]
    linarith
  · have hcast : (a : ℝ) - (b : ℝ) = (k : ℝ) := by exact_mod_cast h
    simpa [hx, hy, h, lt_irrefl, false_or, true_and] using
      (show (a : ℝ) + f - ((b : ℝ) + g) ≤ (k : ℝ) ↔ f ≤ g from by
        constructor <;> intro h' <;> linarith)
  · have hz : k + 1 ≤ a - b := by omega
    have hcast : (k : ℝ) + 1 ≤ (a : ℝ) - (b : ℝ) := by exact_mod_cast hz
    simp only [not_lt_of_gt h, ne_of_gt h, false_and, or_false, iff_false]
    linarith

/-- Quantizing the fractional parts by their relative order preserves every difference
constraint with an integer right-hand side. -/
theorem exists_phase_grid {n : ℕ} (B : Fin n → ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < (B i : ℝ)) :
    ∃ p : (i : Fin n) → Fin ((n + 1) * B i),
      (∀ i, x i = 0 → (p i).val = 0) ∧
      ∀ (i j : Fin n) (k : ℤ),
        ((p i).val : ℝ) / ((n : ℝ) + 1) - ((p j).val : ℝ) / ((n : ℝ) + 1) ≤ (k : ℝ) ↔
          x i - x j ≤ (k : ℝ) := by
  let rank (i : Fin n) := (Finset.univ.filter fun j => Int.fract (x j) < Int.fract (x i)).card
  have hrank_le (i : Fin n) : rank i ≤ n := by
    simpa [rank] using Finset.card_le_univ (Finset.univ.filter fun j => Int.fract (x j) < Int.fract (x i))
  have hrank (i j : Fin n) : rank i ≤ rank j ↔ Int.fract (x i) ≤ Int.fract (x j) := by
    have hsubset (i j : Fin n) (hle : Int.fract (x i) ≤ Int.fract (x j)) :
        (Finset.univ.filter fun a => Int.fract (x a) < Int.fract (x i)) ⊆
          Finset.univ.filter fun a => Int.fract (x a) < Int.fract (x j) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact lt_of_lt_of_le ha hle
    constructor
    · intro hcard
      by_contra! h
      have hlt : rank j < rank i := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset j i h.le, ?_⟩
        intro heq
        have hj : j ∈ Finset.univ.filter (fun a => Int.fract (x a) < Int.fract (x i)) := by
          simpa using h
        rw [← heq] at hj
        simp at hj
      exact (not_lt_of_ge hcard) hlt
    · intro hle
      exact Finset.card_le_card (hsubset i j hle)
  have hfloor (i : Fin n) : (⌊x i⌋.toNat : ℤ) = ⌊x i⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hx i).1)
  have hfloorB (i : Fin n) : ⌊x i⌋.toNat < B i := by
    have hi : ⌊x i⌋ < (B i : ℤ) := Int.floor_lt.mpr (by simpa using (hx i).2)
    have heq := hfloor i
    omega
  let p (i : Fin n) : Fin ((n + 1) * B i) :=
    ⟨(n + 1) * ⌊x i⌋.toNat + rank i, by
      have h := Nat.mul_le_mul_left (n + 1) (show ⌊x i⌋.toNat + 1 ≤ B i from hfloorB i)
      rw [Nat.mul_add, Nat.mul_one] at h
      have := hrank_le i
      omega⟩
  let f (i : Fin n) : ℝ := (rank i : ℝ) / ((n : ℝ) + 1)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hf (i : Fin n) : 0 ≤ f i := by dsimp only [f]; positivity
  have hf' (i : Fin n) : f i < 1 := by
    apply (div_lt_one hpos).mpr
    have h : (rank i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrank_le i
    linarith
  have hp (i : Fin n) : ((p i).val : ℝ) / ((n : ℝ) + 1) = (⌊x i⌋ : ℝ) + f i := by
    dsimp only [p, f]
    push_cast
    have heq : (⌊x i⌋.toNat : ℝ) = (⌊x i⌋ : ℝ) := by exact_mod_cast hfloor i
    rw [heq]
    field_simp
  have hxi (i : Fin n) : x i = (⌊x i⌋ : ℝ) + Int.fract (x i) := by
    unfold Int.fract
    ring
  refine ⟨p, ?_, fun i j k => ?_⟩
  · intro i hi
    have hz : rank i = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hn := Int.fract_nonneg (x j)
      simp [hi, not_lt_of_ge hn] at hj
    simp [p, hi, hz]
  rw [sub_le_int_iff (hp i) (hp j) (hf i) (hf' i) (hf j) (hf' j)]
  rw [sub_le_int_iff (hxi i) (hxi j)
      (Int.fract_nonneg _) (Int.fract_lt_one _) (Int.fract_nonneg _) (Int.fract_lt_one _)]
  have hequiv : f i ≤ f j ↔ Int.fract (x i) ≤ Int.fract (x j) := by
    dsimp only [f]
    rw [div_le_div_iff_of_pos_right hpos]
    exact Iff.trans (by exact_mod_cast (Iff.rfl : rank i ≤ rank j ↔ rank i ≤ rank j)) (hrank i j)
  rw [hequiv]

private theorem interval_witness {n : ℕ} (A B : Fin n → ℤ) (x : Fin n → ℝ)
    (h : ∀ i j, x j - x i ≤ ((B j - A i : ℤ) : ℝ)) :
    ∃ T : ℝ, ∀ i, (A i : ℝ) ≤ T + x i ∧ T + x i ≤ (B i : ℝ) := by
  cases n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (n + 1) => (A i : ℝ) - x i) ⟨0, Finset.mem_univ _⟩
    refine ⟨(A j : ℝ) - x j, fun i => ⟨?_, ?_⟩⟩
    · linarith [hj i (Finset.mem_univ i)]
    · have hi := h j i
      push_cast at hi
      linarith

/-- At any fixed integer periods, common intersections of periodically repeated integer
intervals can be checked on the finite phase grid. The common time can vary with the shift. -/
theorem intervals_of_phase_grid {n : ℕ} (a : Fin n) (P : Fin n → ℕ) (hP : ∀ i, 0 < P i)
    (L U : Fin n → ℤ)
    (hgrid : ∀ p : (i : Fin n) → Fin ((n + 1) * P i),
      (p a).val = 0 → ∃ (T : ℝ) (z : Fin n → ℤ), ∀ i,
        ((P i : ℤ) * z i + L i : ℤ) ≤ T + ((p i).val : ℝ) / ((n : ℝ) + 1) ∧
        T + ((p i).val : ℝ) / ((n : ℝ) + 1) ≤ ((P i : ℤ) * z i + U i : ℤ)) :
    ∀ x : Fin n → ℝ, ∃ (T : ℝ) (z : Fin n → ℤ), ∀ i,
      ((P i : ℤ) * z i + L i : ℤ) ≤ T + x i ∧
      T + x i ≤ ((P i : ℤ) * z i + U i : ℤ) := by
  intro x
  let y (i : Fin n) : ℝ := x i - x a
  let q (i : Fin n) : ℤ := ⌊y i / (P i : ℝ)⌋
  let u (i : Fin n) : ℝ := y i - (P i : ℝ) * (q i : ℝ)
  have hu (i : Fin n) : 0 ≤ u i ∧ u i < (P i : ℝ) := by
    have hp : (0 : ℝ) < (P i : ℝ) := by exact_mod_cast hP i
    have h1 := (le_div_iff₀ hp).mp (Int.floor_le (y i / (P i : ℝ)))
    have h2 := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (y i / (P i : ℝ)))
    change (q i : ℝ) * (P i : ℝ) ≤ y i at h1
    change y i < ((q i : ℝ) + 1) * (P i : ℝ) at h2
    dsimp only [u]
    constructor <;> nlinarith
  have huz : u a = 0 := by simp [u, q, y]
  obtain ⟨p, hp0, hp⟩ := exists_phase_grid P u hu
  obtain ⟨T, z, hz⟩ := hgrid p (hp0 a huz)
  let A (i : Fin n) := (P i : ℤ) * z i + L i
  let B (i : Fin n) := (P i : ℤ) * z i + U i
  have hcompat (i j : Fin n) : u j - u i ≤ ((B j - A i : ℤ) : ℝ) := by
    apply (hp j i (B j - A i)).mp
    have hi := (hz i).1
    have hj := (hz j).2
    change (A i : ℝ) ≤ _ at hi
    change _ ≤ (B j : ℝ) at hj
    push_cast
    linarith
  obtain ⟨T', hT'⟩ := interval_witness A B u hcompat
  refine ⟨T' - x a, fun i => z i + q i, fun i => ?_⟩
  have hi := hT' i
  dsimp only [A, B, u, y] at hi
  push_cast at hi ⊢
  constructor <;> nlinarith [hi.1, hi.2]

end Research
