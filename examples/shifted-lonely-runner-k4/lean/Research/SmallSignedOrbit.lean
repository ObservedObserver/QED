import Research.BoundedReduction
import Research.ResidueOrbit

namespace Research

/-- A signed residue orbit with small representatives either gives a transverse
approximate period, or rescaling and permuting the original speeds recovers the template. -/
theorem shifted_or_scaled_of_small_signed_orbit (p : ℕ) [Fact p.Prime] (hp : 70 ≤ p)
    (v t : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (hpr : ((v 0).gcd (v 1)).gcd ((v 2).gcd (v 3)) = 1) (ht : ∀ i, t i ≤ 7)
    (hor : SignedResidueOrbit p (fun i => (v i : ZMod p)) (fun i => (t i : ZMod p))) :
    (∃ (d : ℕ) (e : Fin 4 ≃ Fin 4), 0 < d ∧ ∀ i, d * v (e i) = t i) ∨
    (∀ s : Fin 4 → ℝ, ∃ T : ℝ, ∀ i : Fin 4, ∀ m : ℤ,
      (1 / 5 : ℝ) ≤ |T * (v i : ℝ) + s i - (m : ℝ)|) := by
  obtain ⟨e, u, hu, hs⟩ := hor
  let h := (u⁻¹ : ZMod p).val
  have hh : (h : ZMod p) = u⁻¹ := ZMod.natCast_zmod_val _
  have signed (i : Fin 4) : ∃ a : ℤ, a.natAbs = t i ∧
      (a : ZMod p) = (h : ZMod p) * (v (e i) : ZMod p) := by
    rcases hs i with he | he
    · refine ⟨(t i : ℤ), by simp, ?_⟩
      change (v (e i) : ZMod p) = u * (t i : ZMod p) at he
      rw [hh, he, ← mul_assoc, inv_mul_cancel₀ hu, one_mul, Int.cast_natCast]
    · refine ⟨-(t i : ℤ), by simp, ?_⟩
      change (v (e i) : ZMod p) = -(u * (t i : ZMod p)) at he
      rw [hh, he, mul_neg, ← mul_assoc, inv_mul_cancel₀ hu, one_mul, Int.cast_neg, Int.cast_natCast]
  choose a ha hcast using signed
  have winding (i : Fin 4) : ∃ w : ℤ, (h : ℤ) * (v (e i) : ℤ) - a i = (p : ℤ) * w := by
    have hz : (((h : ℤ) * (v (e i) : ℤ) - a i : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hcast i, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  choose w hw using winding
  let q := v ∘ e
  by_cases hpar : ∃ r : ℝ, ∀ i, (w i : ℝ) = r * (q i : ℝ)
  · obtain ⟨r, hr⟩ := hpar
    obtain ⟨c, hc⟩ := bezout_four v hpr
    have hq : (∑ i, c (e i) * (q i : ℤ)) = 1 :=
      (Equiv.sum_comp e fun i => c i * (v i : ℤ)).trans hc
    have hqR : (∑ i, (c (e i) : ℝ) * (q i : ℝ)) = 1 := by exact_mod_cast hq
    let z : ℤ := ∑ i, c (e i) * w i
    have hz : (z : ℝ) = r := calc
      _ = ∑ i, (c (e i) : ℝ) * (w i : ℝ) := by dsimp only [z]; push_cast; rfl
      _ = r * ∑ i, (c (e i) : ℝ) * (q i : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = r := by rw [hqR, mul_one]
    let k := (h : ℤ) - (p : ℤ) * z
    have hk : k ≠ 0 := by
      intro hk
      have hzero := congrArg (fun x : ℤ => (x : ZMod p)) hk
      have hzero' : (h : ZMod p) = 0 := by simpa [k] using hzero
      exact inv_ne_zero hu (hh.symm.trans hzero')
    left
    refine ⟨k.natAbs, e, Int.natAbs_pos.mpr hk, fun i => ?_⟩
    have hw' : w i = z * (q i : ℤ) := by
      exact_mod_cast (show (w i : ℝ) = (z : ℝ) * (q i : ℝ) by rw [hz, hr i])
    have hfac : a i = k * (v (e i) : ℤ) := by
      have he := hw i
      change (h : ℤ) * (q i : ℤ) - a i = (p : ℤ) * w i at he
      rw [hw'] at he
      change a i = ((h : ℤ) - (p : ℤ) * z) * (q i : ℤ)
      linear_combination -he
    rw [← ha i, hfac, Int.natAbs_mul, Int.natAbs_natCast]
  · right
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hlarge : (70 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hclose (i : Fin 4) :
        |(w i : ℝ) - (h : ℝ) / (p : ℝ) * (q i : ℝ)| ≤ 1 / 10 := by
      have hwa : (h : ℝ) * (q i : ℝ) - (a i : ℝ) = (p : ℝ) * (w i : ℝ) := by
        exact_mod_cast hw i
      have habs : |(a i : ℝ)| = (t i : ℝ) := by
        rw [← ha i, Nat.cast_natAbs, Int.cast_abs]
      have hsmall : (t i : ℝ) ≤ 7 := by exact_mod_cast ht i
      apply le_of_mul_le_mul_left _ hpR
      nth_rw 1 [← abs_of_pos hpR]
      rw [← abs_mul]
      have hprod :
          (p : ℝ) * ((w i : ℝ) - (h : ℝ) / (p : ℝ) * (q i : ℝ)) = -(a i : ℝ) := by
        have hid : (p : ℝ) * ((h : ℝ) / (p : ℝ) * (q i : ℝ)) =
            (h : ℝ) * (q i : ℝ) := by field_simp
        rw [mul_sub, hid]
        linarith
      rw [hprod, abs_neg, habs]
      linarith
    have hplane := centeredPlane_four_quarter q w (fun i => hpos (e i)) (hinj.comp e.injective) hpar
    have hcenter := centered_of_approximate_period hplane hclose
    norm_num at hcenter
    intro s
    have hshift := centered_implies_shifted (centered_reindex e hcenter) s
    norm_num at hshift
    exact hshift

/-- A shifted witness for a scaled and reindexed template rescales back to the input speeds. -/
theorem shifted_of_scaled_template (v t : Fin 4 → ℕ) (d : ℕ) (e : Fin 4 ≃ Fin 4)
    (h : ∀ i, d * v (e i) = t i)
    (hshift : ∀ s : Fin 4 → ℝ, ∃ T : ℝ, ∀ i : Fin 4, ∀ m : ℤ,
      (1 / 5 : ℝ) ≤ |T * (t i : ℝ) + s i - (m : ℝ)|) (s : Fin 4 → ℝ) :
    ∃ T : ℝ, ∀ i : Fin 4, ∀ m : ℤ,
      (1 / 5 : ℝ) ≤ |T * (v i : ℝ) + s i - (m : ℝ)| := by
  obtain ⟨T, hT⟩ := hshift (s ∘ e)
  refine ⟨T * (d : ℝ), fun i m => ?_⟩
  have hcast : (d : ℝ) * (v i : ℝ) = (t (e.symm i) : ℝ) := by
    exact_mod_cast (show d * v i = t (e.symm i) by simpa using h (e.symm i))
  rw [mul_assoc, hcast]
  simpa using hT (e.symm i) m

end Research
