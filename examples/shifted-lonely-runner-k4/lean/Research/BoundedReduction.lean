import Research.PlanarCover

namespace Research

private theorem sort_speeds (v : Fin 4 → ℕ) (hv : Function.Injective v) :
    ∃ e : Fin 4 ≃ Fin 4, StrictMono (v ∘ e) := by
  let S := Finset.univ.image v
  have hcard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let f := S.orderEmbOfFin hcard
  have hf (i : Fin 4) : ∃ j, v j = f i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard i)
    exact ⟨j, hj⟩
  choose g hg using hf
  have hgi : Function.Injective g := by
    intro i j h
    apply f.injective
    rw [← hg i, ← hg j, h]
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi), ?_⟩
  intro i j hij
  change v (g i) < v (g j)
  rw [hg i, hg j]
  exact f.strictMono hij

/-- Bézout's identity means that the nested greatest common divisor is one. -/
theorem gcd_four_eq_one_of_sum (v : Fin 4 → ℕ) (c : Fin 4 → ℤ)
    (hbez : (∑ i, c i * (v i : ℤ)) = 1) :
    ((v 0).gcd (v 1)).gcd ((v 2).gcd (v 3)) = 1 := by
  let a := (v 0).gcd (v 1)
  let b := (v 2).gcd (v 3)
  let d := a.gcd b
  have hda : d ∣ a := Nat.gcd_dvd_left _ _
  have hdb : d ∣ b := Nat.gcd_dvd_right _ _
  have hdiv (i : Fin 4) : d ∣ v i := by
    fin_cases i
    · exact hda.trans (Nat.gcd_dvd_left _ _)
    · exact hda.trans (Nat.gcd_dvd_right _ _)
    · exact hdb.trans (Nat.gcd_dvd_left _ _)
    · exact hdb.trans (Nat.gcd_dvd_right _ _)
  have hsum : (d : ℤ) ∣ ∑ i, c i * (v i : ℤ) := by
    apply Finset.dvd_sum
    intro i _
    have hi : (d : ℤ) ∣ (v i : ℤ) := by exact_mod_cast hdiv i
    rw [mul_comm]
    exact dvd_mul_of_dvd_left hi _
  rw [hbez] at hsum
  have hn : d ∣ 1 := by exact_mod_cast hsum
  exact Nat.dvd_one.mp hn

/-- It suffices to prove the bound for sorted, primitive speed tuples up to 1000. -/
theorem shifted_four_of_sorted_bounded
    (hbounded : ∀ v : Fin 4 → ℕ, (∀ i, 0 < v i) → StrictMono v →
      (∀ i, v i ≤ 1000) → ((v 0).gcd (v 1)).gcd ((v 2).gcd (v 3)) = 1 →
      ∀ s : Fin 4 → ℝ, ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ,
        (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)|)
    (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  obtain ⟨d, u, c, hd, hupos, huinj, hdu, hbez⟩ := normalize_four v hpos hinj
  have hg : ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (u i : ℝ) + s i - (m : ℝ)| := by
    by_cases hsmall : ∀ i, u i ≤ 1000
    · obtain ⟨e, he⟩ := sort_speeds u huinj
      let q := u ∘ e
      have hbez' : (∑ i, c (e i) * (q i : ℤ)) = 1 :=
        (Equiv.sum_comp e fun i => c i * (u i : ℤ)).trans hbez
      obtain ⟨t, ht⟩ := hbounded q (fun i => hupos (e i)) he (fun i => hsmall (e i))
        (gcd_four_eq_one_of_sum q (c ∘ e) hbez') (s ∘ e)
      exact ⟨t, fun i m => by simpa [q, Function.comp_def] using ht (e.symm i) m⟩
    · push Not at hsmall
      obtain ⟨j, hj⟩ := hsmall
      exact shifted_four_large_primitive u hupos huinj c hbez j hj s
  obtain ⟨t, ht⟩ := hg
  have hdenom : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨t / (d : ℝ), fun i m => ?_⟩
  have hscale : (d : ℝ) * (u i : ℝ) = (v i : ℝ) := by exact_mod_cast hdu i
  rw [← hscale, ← mul_assoc, div_mul_cancel₀ _ hdenom]
  exact ht i m

theorem bezout_four (v : Fin 4 → ℕ)
    (hpr : ((v 0).gcd (v 1)).gcd ((v 2).gcd (v 3)) = 1) :
    ∃ c : Fin 4 → ℤ, (∑ i, c i * (v i : ℤ)) = 1 := by
  let a := (v 0).gcd (v 1)
  let b := (v 2).gcd (v 3)
  let c : Fin 4 → ℤ := ![
    a.gcdA b * (v 0).gcdA (v 1), a.gcdA b * (v 0).gcdB (v 1),
    a.gcdB b * (v 2).gcdA (v 3), a.gcdB b * (v 2).gcdB (v 3)]
  refine ⟨c, ?_⟩
  have h := Nat.gcd_eq_gcd_ab a b
  change a.gcd b = 1 at hpr
  rw [hpr] at h
  have ha : (a : ℤ) = (v 0 : ℤ) * (v 0).gcdA (v 1) + (v 1 : ℤ) * (v 0).gcdB (v 1) :=
    Nat.gcd_eq_gcd_ab _ _
  have hb : (b : ℤ) = (v 2 : ℤ) * (v 2).gcdA (v 3) + (v 3 : ℤ) * (v 2).gcdB (v 3) :=
    Nat.gcd_eq_gcd_ab _ _
  calc
    _ = (a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b := by
      rw [ha, hb]
      simp [Fin.sum_univ_four, c]
      ring
    _ = 1 := by exact_mod_cast h.symm

/-- An integer certificate for an approximate transverse period proves the four-runner bound. -/
theorem shifted_four_of_integer_approx_period (v : Fin 4 → ℕ)
    (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (hpr : ((v 0).gcd (v 1)).gcd ((v 2).gcd (v 3)) = 1)
    (k q : ℕ) (hq : 0 < q) (w : Fin 4 → ℤ) (j : Fin 4)
    (hwj : 0 < w j) (hprev : w j < (v j : ℤ))
    (hw : ∀ i, 10 * |(q : ℤ) * w i - (k : ℤ) * (v i : ℤ)| ≤ (q : ℤ))
    (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  obtain ⟨c, hbez⟩ := bezout_four v hpr
  have htrans : ¬ ∃ r : ℝ, ∀ i, (w i : ℝ) = r * (v i : ℝ) := by
    rintro ⟨r, hr⟩
    have hrj := hr j
    have hvj : (0 : ℝ) < (v j : ℝ) := by exact_mod_cast hpos j
    have h1 : (0 : ℝ) < (w j : ℝ) := by exact_mod_cast hwj
    have h2 : (w j : ℝ) < (v j : ℝ) := by exact_mod_cast hprev
    have hr0 : 0 < r := by
      apply pos_of_mul_pos_left _ hvj.le
      rwa [← hrj]
    have hr1 : r < 1 := by
      by_contra! h
      have hmul := mul_le_mul_of_nonneg_right h hvj.le
      rw [one_mul, ← hrj] at hmul
      linarith
    let d : ℤ := ∑ i, c i * w i
    have hbezR : (∑ i, (c i : ℝ) * (v i : ℝ)) = 1 := by exact_mod_cast hbez
    have hd : (d : ℝ) = r := calc
      _ = ∑ i, (c i : ℝ) * (w i : ℝ) := by dsimp only [d]; push_cast; rfl
      _ = r * ∑ i, (c i : ℝ) * (v i : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = _ := by rw [hbezR, mul_one]
    have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < (d : ℝ) by rwa [hd])
    have hd1 : d < 1 := by exact_mod_cast (show (d : ℝ) < (1 : ℝ) by rwa [hd])
    omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hClose (i : Fin 4) : |(w i : ℝ) - (k : ℝ) / (q : ℝ) * (v i : ℝ)| ≤ 1 / 10 := by
    have hmag : (10 : ℝ) * |(q : ℝ) * (w i : ℝ) - (k : ℝ) * (v i : ℝ)| ≤ (q : ℝ) := by
      exact_mod_cast hw i
    apply le_of_mul_le_mul_left _ hqR
    nth_rw 1 [← abs_of_pos hqR]
    rw [← abs_mul]
    have hcancel : (q : ℝ) * ((w i : ℝ) - (k : ℝ) / (q : ℝ) * (v i : ℝ)) =
        (q : ℝ) * (w i : ℝ) - (k : ℝ) * (v i : ℝ) := by field_simp
    rw [hcancel]
    linarith
  have h := centered_implies_shifted
    (centered_of_approximate_period (centeredPlane_four_quarter v w hpos hinj htrans) hClose) s
  norm_num at h
  exact h

end Research
