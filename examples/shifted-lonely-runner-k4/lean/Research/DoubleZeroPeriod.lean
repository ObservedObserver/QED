import Research.BoundedReduction

namespace Research

/-- Two velocities divisible by the same integer above one hundred leave only
two fractional coordinates in the pigeonhole argument. -/
theorem shifted_of_two_divisibilities (p : ℕ) (hp : 100 < p) (v : Fin 4 → ℕ)
    (hpos : ∀ a, 0 < v a) (hinj : Function.Injective v)
    (hpr : ((v 0).gcd (v 1)).gcd ((v 2).gcd (v 3)) = 1)
    (i j : Fin 4) (hij : i ≠ j) (hi : p ∣ v i) (hj : p ∣ v j)
    (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ a : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v a : ℝ) + s a - (m : ℝ)| := by
  let S := ((Finset.univ : Finset (Fin 4)).erase i).erase j
  have hjS : j ∈ (Finset.univ : Finset (Fin 4)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hcard : S.card = 2 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hjS, Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hS : ({a,b} : Finset (Fin 4)) = S := Finset.eq_of_subset_of_card_le
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb)
    (by rw [Finset.card_pair hab, hcard])
  let q : Fin 3 → ℕ := ![v a, v b, p]
  have hlarge : 10 ^ 2 < q (Fin.last 2) := hp
  obtain ⟨τ, u, hτ0, hτ1, huLast, hu⟩ :=
    exists_approximate_period (n := 2) (N := 10) (by decide) q hlarge
  have hu2 : (u 2 : ℝ) = τ * (p : ℝ) := huLast
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hu2R : (0 : ℝ) < (u 2 : ℝ) := by rw [hu2]; exact mul_pos hτ0 hpR
  have hu2Z : 0 < u 2 := by exact_mod_cast hu2R
  let k : ℕ := (u 2).toNat
  have hk : (k : ℤ) = u 2 := Int.toNat_of_nonneg hu2Z.le
  have hkR : (k : ℝ) = τ * (p : ℝ) := by
    have hk' : (k : ℝ) = (u 2 : ℝ) := by exact_mod_cast hk
    exact hk'.trans hu2
  let w (x : Fin 4) : ℤ := if x = i ∨ x = j then
    u 2 * ((v x / p : ℕ) : ℤ) else if x = a then u 0 else u 1
  have hExact (x : Fin 4) (hx : x = i ∨ x = j) : (w x : ℝ) = τ * (v x : ℝ) := by
    have hd : p ∣ v x := by
      rcases hx with h | h
      · exact h ▸ hi
      · exact h ▸ hj
    have hdR : (p : ℝ) * ((v x / p : ℕ) : ℝ) = (v x : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    simp only [w, hx, ite_true, Int.cast_mul, Int.cast_natCast]
    rw [hu2, mul_assoc, hdR]
  have hiR : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hpos i
  have hwiR : (w i : ℝ) = τ * (v i : ℝ) := hExact i (Or.inl rfl)
  have hwposR : (0 : ℝ) < (w i : ℝ) := by rw [hwiR]; exact mul_pos hτ0 hiR
  have hwltR : (w i : ℝ) < (v i : ℝ) := by
    rw [hwiR]
    simpa using mul_lt_mul_of_pos_right hτ1 hiR
  have hwclose (x : Fin 4) : |(w x : ℝ) - τ * (v x : ℝ)| ≤ 1 / 10 := by
    by_cases hx : x = i ∨ x = j
    · rw [hExact x hx, sub_self, abs_zero]
      norm_num
    · push Not at hx
      have hm : x ∈ S := by simp [S, hx.1, hx.2]
      have hcases : x = a ∨ x = b := by simpa [← hS] using hm
      have hnot : ¬ (x = i ∨ x = j) := fun h => h.elim hx.1 hx.2
      rcases hcases with h | h
      · have hna : ¬ (a = i ∨ a = j) := h ▸ hnot
        rw [h]
        simpa [w, hna, q] using hu (0 : Fin 3)
      · have hnb : ¬ (b = i ∨ b = j) := h ▸ hnot
        rw [h]
        simpa [w, hnb, hab.symm, q] using hu (1 : Fin 3)
  apply shifted_four_of_integer_approx_period v hpos hinj hpr k p hp0 w i
  · exact_mod_cast hwposR
  · exact_mod_cast hwltR
  · intro x
    have he : (p : ℝ) * (w x : ℝ) - (k : ℝ) * (v x : ℝ) =
        (p : ℝ) * ((w x : ℝ) - τ * (v x : ℝ)) := by rw [hkR]; ring
    have hh : (10 : ℝ) * |(p : ℝ) * (w x : ℝ) - (k : ℝ) * (v x : ℝ)| ≤ (p : ℝ) := by
      rw [he, abs_mul, abs_of_pos hpR]
      linarith only [mul_le_mul_of_nonneg_left (hwclose x) hpR.le]
    exact_mod_cast hh

/-- A double zero at either large prime proves continuous real-time coverage directly. -/
theorem shifted_of_two_zero_residues (p : ℕ) (hp : 100 < p) (v : Fin 4 → ℕ)
    (hpos : ∀ a, 0 < v a) (hinj : Function.Injective v)
    (hpr : ((v 0).gcd (v 1)).gcd ((v 2).gcd (v 3)) = 1)
    (hz : ∃ i j : Fin 4, i ≠ j ∧ (v i : ZMod p) = 0 ∧ (v j : ZMod p) = 0)
    (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ a : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v a : ℝ) + s a - (m : ℝ)| := by
  obtain ⟨i, j, hij, hi, hj⟩ := hz
  have hd (a : Fin 4) (ha : (v a : ZMod p) = 0) : p ∣ v a := by
    have hh : ((v a : ℤ) : ZMod p) = 0 := by exact_mod_cast ha
    have hh' := (ZMod.intCast_zmod_eq_zero_iff_dvd (v a : ℤ) p).mp hh
    exact_mod_cast hh'
  exact shifted_of_two_divisibilities p hp v hpos hinj hpr i j hij (hd i hi) (hd j hj) s

end Research
