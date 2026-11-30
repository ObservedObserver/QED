import Research.PlaneTriple
import Research.PlanarSelection

namespace Research

private theorem order_zero_columns (v : Fin 4 → ℕ) (hinj : Function.Injective v) (l : Fin 4) :
    ∃ e : Fin 4 ≃ Fin 4, e 3 = l ∧ v (e 2) < v (e 1) ∧ v (e 1) < v (e 0) := by
  let s := (Finset.univ : Finset (Fin 4)).erase l
  have hs_card : s.card = 3 := by
    dsimp only [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ l)]
    decide
  have hs : s.Nonempty := Finset.card_pos.mp (by rw [hs_card]; decide)
  obtain ⟨i, hi, hiV⟩ := Finset.exists_max_image s v hs
  obtain ⟨k, hk, hkV⟩ := Finset.exists_min_image s v hs
  have hik : i ≠ k := by
    intro h
    subst k
    have hsub : s ⊆ {i} := by
      intro x hx
      exact Finset.mem_singleton.mpr (hinj (le_antisymm (hiV x hx) (hkV x hx)))
    have hbound := Finset.card_le_card hsub
    simp [hs_card] at hbound
  let s' := (s.erase i).erase k
  have hk' : k ∈ s.erase i := Finset.mem_erase.mpr ⟨hik.symm, hk⟩
  have hs'_card : s'.card = 1 := by
    dsimp only [s']
    rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem hi, hs_card]
  obtain ⟨j, hj⟩ : s'.Nonempty := Finset.card_pos.mp (by rw [hs'_card]; decide)
  have hjk := (Finset.mem_erase.mp hj).1
  have hji := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  have hj' := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
  have hil := (Finset.mem_erase.mp hi).1
  have hjl := (Finset.mem_erase.mp hj').1
  have hkl := (Finset.mem_erase.mp hk).1
  let f : Fin 4 → Fin 4 := ![i, j, k, l]
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp_all [f, Ne.symm hji, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  refine ⟨e, rfl, ?_, ?_⟩
  · exact lt_of_le_of_ne (hkV j hj') (fun h => hjk (hinj h.symm))
  · exact lt_of_le_of_ne (hiV j hj') (fun h => hji (hinj h))

private theorem selection_inequality_zero {A B D : ℤ} (hA : 0 < A)
    (hAB : A < B) (hBD : B < D) :
    2 * A * B + 2 * D ≤ (A + B) * D ∨ (A = 1 ∧ B = 2 ∧ D = 3) := by
  by_cases hB : 3 ≤ B
  · left
    have h₁ := mul_nonneg (show 0 ≤ A + B - 2 by omega) (show 0 ≤ D - (B + 1) by omega)
    have h₂ := mul_nonneg (show 0 ≤ B - A - 1 by omega) (show 0 ≤ B - 1 by omega)
    nlinarith only [h₁, h₂, hB]
  · have heA : A = 1 := by omega
    have heB : B = 2 := by omega
    subst A
    subst B
    by_cases hD : D = 3
    · exact Or.inr ⟨rfl, rfl, hD⟩
    · left
      omega

private theorem sorted_zero_minors (a b : Fin 4 → ℤ) (v : Fin 4 → ℕ)
    (hv : ∀ i, 0 < v i) (hv₁ : v 1 < v 0) (hv₂ : v 2 < v 1)
    (ha3 : a 3 = 0) (hb3 : b 3 = 0)
    (ha : planeDotInt a (fun i => (v i : ℤ)) = 0)
    (hb : planeDotInt b (fun i => (v i : ℤ)) = 0)
    (hsurj : ∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q) :
    let g : Fin 4 → ℤ × ℤ := fun i => (a i, b i)
    0 < |planarMinor g 0 1| ∧ |planarMinor g 0 1| < |planarMinor g 0 2| ∧
      |planarMinor g 0 2| < |planarMinor g 1 2| := by
  let p := planeMinor a b 0 1
  let q := planeMinor a b 0 2
  let r := planeMinor a b 1 2
  simp only [planeDotInt, Fin.sum_univ_four, ha3, hb3, zero_mul, add_zero] at ha hb
  have h₁ : r * (v 1 : ℤ) = -q * (v 0 : ℤ) := by
    dsimp only [r, q, planeMinor]
    linear_combination b 2 * ha - a 2 * hb
  have h₂ : r * (v 2 : ℤ) = p * (v 0 : ℤ) := by
    dsimp only [r, p, planeMinor]
    linear_combination a 1 * hb - b 1 * ha
  have hr : r ≠ 0 := by
    intro he
    have hv0 : (v 0 : ℤ) ≠ 0 := by exact_mod_cast (hv 0).ne'
    have hp : p = 0 := by
      rw [he, zero_mul, eq_comm, mul_eq_zero] at h₂
      exact h₂.resolve_right hv0
    have hq : q = 0 := by
      rw [he, zero_mul, eq_comm, mul_eq_zero, neg_eq_zero] at h₁
      exact h₁.resolve_right hv0
    obtain ⟨c, hc1, hc2⟩ := hsurj 1 0
    obtain ⟨d, hd1, hd2⟩ := hsurj 0 1
    have hdet : planeDotInt a c * planeDotInt b d - planeDotInt b c * planeDotInt a d =
        p * (c 0 * d 1 - c 1 * d 0) + q * (c 0 * d 2 - c 2 * d 0) +
          r * (c 1 * d 2 - c 2 * d 1) := by
      simp only [planeDotInt, p, q, r, planeMinor, Fin.sum_univ_four, ha3, hb3, zero_mul, add_zero]
      ring
    rw [hc1, hc2, hd1, hd2, hp, hq, he] at hdet
    norm_num at hdet
  have h₁' := congrArg Int.natAbs h₁
  have h₂' := congrArg Int.natAbs h₂
  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at h₁' h₂'
  have hr' : 0 < r.natAbs := Int.natAbs_pos.mpr hr
  have hp' : 0 < p.natAbs := by
    by_contra! h
    have he : p.natAbs = 0 := by omega
    have hp := Nat.mul_pos hr' (hv 2)
    rw [h₂', he, zero_mul] at hp
    omega
  have hpq : p.natAbs < q.natAbs := by
    apply (Nat.mul_lt_mul_right (hv 0)).mp
    rw [← h₂', ← h₁']
    exact Nat.mul_lt_mul_of_pos_left hv₂ hr'
  have hqr : q.natAbs < r.natAbs := by
    apply (Nat.mul_lt_mul_right (hv 0)).mp
    rw [← h₁']
    exact Nat.mul_lt_mul_of_pos_left hv₁ hr'
  have hminor (i j : Fin 4) :
      planarMinor (fun i => (a i, b i)) i j = planeMinor a b i j := by
    simp only [planarMinor, planeMinor]
    ring
  simp only [hminor]
  change 0 < |p| ∧ |p| < |q| ∧ |q| < |r|
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact_mod_cast (show 0 < p.natAbs ∧ p.natAbs < q.natAbs ∧ q.natAbs < r.natAbs from ⟨hp', hpq, hqr⟩)

/-- If a planar projection has a zero column, then its other three determinant
magnitudes are ordered by the three complementary speeds. -/
theorem exists_zero_column_planar_selection (a b : Fin 4 → ℤ) (v : Fin 4 → ℕ) (l : Fin 4)
    (hv : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (ha0 : a l = 0) (hb0 : b l = 0)
    (ha : planeDotInt a (fun i => (v i : ℤ)) = 0)
    (hb : planeDotInt b (fun i => (v i : ℤ)) = 0)
    (hsurj : ∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q) :
    ∃ e : Fin 4 ≃ Fin 4, e 3 = l ∧
      let g : Fin 4 → ℤ × ℤ := fun i => (a i, b i)
      let A := |planarMinor g (e 0) (e 1)|
      let B := |planarMinor g (e 0) (e 2)|
      let D := |planarMinor g (e 1) (e 2)|
      0 < A ∧ A < B ∧ B < D ∧
        (2 * A * B + 2 * D ≤ (A + B) * D ∨ (A = 1 ∧ B = 2 ∧ D = 3)) := by
  obtain ⟨e, he, he₂, he₁⟩ := order_zero_columns v hinj l
  let A := a ∘ e
  let B := b ∘ e
  let V := v ∘ e
  have hAz : planeDotInt A (fun i => (V i : ℤ)) = 0 :=
    (Equiv.sum_comp e fun i => a i * (v i : ℤ)).trans ha
  have hBz : planeDotInt B (fun i => (V i : ℤ)) = 0 :=
    (Equiv.sum_comp e fun i => b i * (v i : ℤ)).trans hb
  have hsurj' (p q : ℤ) : ∃ z : Fin 4 → ℤ, planeDotInt A z = p ∧ planeDotInt B z = q := by
    obtain ⟨z, hza, hzb⟩ := hsurj p q
    exact ⟨z ∘ e, (Equiv.sum_comp e fun i => a i * z i).trans hza,
      (Equiv.sum_comp e fun i => b i * z i).trans hzb⟩
  have hA3 : A 3 = 0 := by simpa [A, he] using ha0
  have hB3 : B 3 = 0 := by simpa [B, he] using hb0
  obtain ⟨hA, hAB, hBD⟩ := sorted_zero_minors A B V (fun i => hv (e i)) he₁ he₂ hA3 hB3 hAz hBz hsurj'
  exact ⟨e, he, hA, hAB, hBD, selection_inequality_zero hA hAB hBD⟩

private theorem planar_coverage_of_small_zero_column
    (a b : Fin 4 → ℤ) (v : Fin 4 → ℕ) (e : Fin 4 ≃ Fin 4)
    (hv : ∀ i, 0 < v i) (ha0 : a (e 3) = 0) (hb0 : b (e 3) = 0)
    (ha : planeDotInt a (fun i => (v i : ℤ)) = 0)
    (hb : planeDotInt b (fun i => (v i : ℤ)) = 0)
    (hsurj : ∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q)
    (hA : |planarMinor (fun i => (a i, b i)) (e 0) (e 1)| = 1)
    (hB : |planarMinor (fun i => (a i, b i)) (e 0) (e 2)| = 2)
    (hD : |planarMinor (fun i => (a i, b i)) (e 1) (e 2)| = 3) :
    ∀ X Y : ℝ, ∃ p q : ℤ, ∃ c : Fin 4 → ℝ,
      (∀ i, |c i| ≤ 1 / 4) ∧ X - (p : ℝ) = planeDot a c ∧ Y - (q : ℝ) = planeDot b c := by
  let e' := (Equiv.swap (0 : Fin 4) 2).trans e
  have he0 : e' 0 = e 2 := by
    dsimp only [e', Equiv.trans_apply]
    rw [Equiv.swap_apply_left]
  have he1 : e' 1 = e 1 := by
    dsimp only [e', Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2)]
  have he2 : e' 2 = e 0 := by
    dsimp only [e', Equiv.trans_apply]
    rw [Equiv.swap_apply_right]
  have he3 : e' 3 = e 3 := by
    dsimp only [e', Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
  have hcast (i j : Fin 4) (n : ℕ)
      (h : |planarMinor (fun i => (a i, b i)) i j| = (n : ℤ)) :
      (planeMinor a b j i).natAbs = n := by
    have hh : planeMinor a b j i = -planarMinor (fun i => (a i, b i)) i j := by
      simp only [planeMinor, planarMinor]
      ring
    have hR : ((planeMinor a b j i).natAbs : ℤ) = (n : ℤ) := by
      rw [Int.natCast_natAbs, hh, abs_neg, h]
    exact_mod_cast hR
  apply planar_coverage_of_permuted_zero_column_triple_123 a b v e' 1 (by decide) (hv _)
    ((congrArg a he3).trans ha0) ((congrArg b he3).trans hb0) ha hb _ _ _ hsurj
  · rw [he1, he2]
    exact hcast (e 0) (e 1) 1 hA
  · rw [he0, he2]
    exact hcast (e 0) (e 2) 2 hB
  · rw [he0, he1]
    exact hcast (e 1) (e 2) 3 hD

/-- Reduction of the zero-column case to the determinant covering criterion.
The exceptional determinant triple is covered directly. -/
theorem planar_coverage_of_zero_column
    (a b : Fin 4 → ℤ) (v : Fin 4 → ℕ) (l : Fin 4)
    (hv : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (ha0 : a l = 0) (hb0 : b l = 0)
    (ha : planeDotInt a (fun i => (v i : ℤ)) = 0)
    (hb : planeDotInt b (fun i => (v i : ℤ)) = 0)
    (hsurj : ∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q)
    (hcriterion : ∀ (e : Fin 4 ≃ Fin 4), e 3 = l →
      let g : Fin 4 → ℤ × ℤ := fun i => (a i, b i)
      let A := |planarMinor g (e 0) (e 1)|
      let B := |planarMinor g (e 0) (e 2)|
      let D := |planarMinor g (e 1) (e 2)|
      0 < A → A ≤ B → B ≤ D → 2 * A * B + 2 * D ≤ (A + B) * D →
      ∀ X Y : ℝ, ∃ p q : ℤ, ∃ c : Fin 4 → ℝ,
        (∀ i, |c i| ≤ 1 / 4) ∧ X - (p : ℝ) = planeDot a c ∧ Y - (q : ℝ) = planeDot b c) :
    ∀ X Y : ℝ, ∃ p q : ℤ, ∃ c : Fin 4 → ℝ,
      (∀ i, |c i| ≤ 1 / 4) ∧ X - (p : ℝ) = planeDot a c ∧ Y - (q : ℝ) = planeDot b c := by
  obtain ⟨e, he, hA, hAB, hBD, hineq | ⟨h1, h2, h3⟩⟩ :=
    exists_zero_column_planar_selection a b v l hv hinj ha0 hb0 ha hb hsurj
  · exact hcriterion e he hA hAB.le hBD.le hineq
  · exact planar_coverage_of_small_zero_column a b v e hv (he ▸ ha0) (he ▸ hb0)
      ha hb hsurj h1 h2 h3

end Research
