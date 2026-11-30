import Research.ResidueOrbit
import Research.TripleData107

namespace Research

private theorem fold_nonzero {p : ℕ} [NeZero p] (x : ZMod p) (hx : x ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ p / 2 ∧ SameSignedResidue x (n : ZMod p) := by
  have hn := (ZMod.val_ne_zero x).mpr hx
  have hlt := ZMod.val_lt x
  by_cases h : x.val ≤ p / 2
  · exact ⟨x.val, by omega, h, Or.inl (ZMod.natCast_zmod_val x).symm⟩
  · refine ⟨p - x.val, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

private theorem normalized_triple {p : ℕ} [Fact p.Prime] (v : Fin 3 → ZMod p)
    (hv : ∀ i, v i ≠ 0) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ p / 2 ∧
      SignedResidueOrbit p v ![(1 : ZMod p), (a : ZMod p), (b : ZMod p)] := by
  let x := v 0
  have hx : x ≠ 0 := hv 0
  obtain ⟨a, ha, ha', hA⟩ := fold_nonzero (x⁻¹ * v 1) (mul_ne_zero (inv_ne_zero hx) (hv 1))
  obtain ⟨b, hb, hb', hB⟩ := fold_nonzero (x⁻¹ * v 2) (mul_ne_zero (inv_ne_zero hx) (hv 2))
  have hs (j : Fin 3) (n : ℕ) (hn : SameSignedResidue (x⁻¹ * v j) (n : ZMod p)) :
      SameSignedResidue (v j) (x * (n : ZMod p)) := by
    have he : x * (x⁻¹ * v j) = v j := by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    rcases hn with h | h
    · exact Or.inl (by rw [← h, he])
    · exact Or.inr (by rw [← mul_neg, ← h, he])
  by_cases hab : a ≤ b
  · refine ⟨a, b, ha, hab, hb', Equiv.refl _, x, hx, fun i => ?_⟩
    fin_cases i
    · simp [SameSignedResidue, x]
    · exact hs 1 a hA
    · exact hs 2 b hB
  · let e := Equiv.swap (1 : Fin 3) 2
    have e0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have e1 : e 1 = 2 := Equiv.swap_apply_left _ _
    have e2 : e 2 = 1 := Equiv.swap_apply_right _ _
    refine ⟨b, a, hb, by omega, ha', e, x, hx, fun i => ?_⟩
    fin_cases i
    · simp [SameSignedResidue, x, show e ((0 : Fin 3)) = 0 from e0]
    · simpa [e1] using hs 2 b hB
    · simpa [e2] using hs 1 a hA

private theorem triple_cover_of_orbit {p : ℕ} [Fact p.Prime] {v w : Fin 3 → ZMod p}
    (h : SignedResidueOrbit p v w) (hw : CyclicCoverageThree p w) :
    CyclicCoverageThree p v := by
  obtain ⟨e, a, ha, he⟩ := h
  apply CyclicCoverageThree.of_reindex e
  let u := Units.mk0 a ha
  apply CyclicCoverageThree.of_unit_mul u⁻¹
  let neg (i : Fin 3) : Bool := decide (v (e i) ≠ a * w i)
  apply CyclicCoverageThree.of_signs neg
  have heq : (fun i => if neg i then -((↑u⁻¹ : ZMod p) * (v ∘ e) i)
      else (↑u⁻¹ : ZMod p) * (v ∘ e) i) = w := by
    funext i
    have hu : (↑u⁻¹ : ZMod p) * a = 1 := by
      change (↑u⁻¹ : ZMod p) * (↑u : ZMod p) = 1
      exact Units.inv_mul u
    by_cases hi : v (e i) = a * w i
    · have hneg : neg i = false := by simp [neg, hi]
      rw [hneg]
      change (↑u⁻¹ : ZMod p) * v (e i) = w i
      rw [hi, ← mul_assoc, hu, one_mul]
    · have hn := (he i).resolve_left hi
      have hneg : neg i = true := by simp [neg, hi]
      rw [hneg]
      change -((↑u⁻¹ : ZMod p) * v (e i)) = w i
      rw [hn, mul_neg, neg_neg, ← mul_assoc, hu, one_mul]
  simpa only [heq] using hw

private theorem triple_orbit_trans {p : ℕ} [Fact p.Prime] {u v w : Fin 3 → ZMod p}
    (h : SignedResidueOrbit p u v) (h' : SignedResidueOrbit p v w) :
    SignedResidueOrbit p u w := by
  obtain ⟨e, a, ha, he⟩ := h
  obtain ⟨f, b, hb, hf⟩ := h'
  refine ⟨f.trans e, a * b, mul_ne_zero ha hb, fun i => ?_⟩
  change SameSignedResidue (u (e (f i))) (a * b * w i)
  rcases he (f i) with h1 | h1 <;> rcases hf i with h2 | h2 <;>
    simp [SameSignedResidue, h1, h2, mul_assoc]

private def rotate3 : Fin 3 ≃ Fin 3 :=
  (Equiv.swap 0 2).trans (Equiv.swap 0 1)

private theorem rotate0 : rotate3 0 = 2 := by decide
private theorem rotate1 : rotate3 1 = 0 := by decide
private theorem rotate2 : rotate3 2 = 1 := by decide

private theorem repeated_normal_form {p d r : ℕ} [NeZero p] (hd : (d : ZMod p) ≠ 0)
    (hr : SameSignedResidue (1 : ZMod p) ((d : ZMod p) * (r : ZMod p))) :
    SignedResidueOrbit p ![(1 : ZMod p), (d : ZMod p), (d : ZMod p)]
      ![(1 : ZMod p), 1, (r : ZMod p)] := by
  let e := rotate3.symm
  have h0 : e 0 = 1 := rotate3.symm_apply_eq.mpr rotate1.symm
  have h1 : e 1 = 2 := rotate3.symm_apply_eq.mpr rotate2.symm
  have h2 : e 2 = 0 := rotate3.symm_apply_eq.mpr rotate0.symm
  refine ⟨e, (d : ZMod p), hd, fun i => ?_⟩
  fin_cases i
  · simp [SameSignedResidue, h0]
  · simp [SameSignedResidue, h1]
  · simpa [h2] using hr

private theorem triple_orbit_refl {p : ℕ} [Fact p.Prime] (v : Fin 3 → ZMod p) :
    SignedResidueOrbit p v v :=
  ⟨Equiv.refl _, 1, one_ne_zero, fun i => Or.inl (by simp)⟩

theorem cyclicTriple107_classify (v : Fin 3 → ZMod 107) (hv : ∀ i, v i ≠ 0) :
    CyclicCoverageThree 107 v ∨ ∃ r : ℕ, TripleExceptionalRatio r ∧
      SignedResidueOrbit 107 v ![(1 : ZMod 107), 1, (r : ZMod 107)] := by
  let _ : Fact (Nat.Prime 107) := ⟨by decide⟩
  obtain ⟨a, b, ha, hab, hb, hform⟩ := normalized_triple v hv
  by_cases h : BadTriple107 a b
  · right
    rcases h with ⟨rfl, hr⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨b, hr, hform⟩
    · exact ⟨4, Or.inr (Or.inr rfl), triple_orbit_trans hform
        (repeated_normal_form (by decide) (by left; decide))⟩
    · exact ⟨2, Or.inr (Or.inl rfl), triple_orbit_trans hform
        (repeated_normal_form (by decide) (by right; decide))⟩
  · exact Or.inl (triple_cover_of_orbit hform (cyclicThree107_normalized a b ha hab hb h))

end Research
