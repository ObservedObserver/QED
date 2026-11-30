import Research.Reduction

namespace Research

/-- Integer evaluation of a row on an integer vector. -/
def planeDotInt (a x : Fin 4 → ℤ) : ℤ := ∑ i, a i * x i

/-- Real evaluation of an integer row. -/
def planeDot (a : Fin 4 → ℤ) (x : Fin 4 → ℝ) : ℝ := ∑ i, (a i : ℝ) * x i

private theorem planeDot_cast (a x : Fin 4 → ℤ) :
    planeDot a (fun i => (x i : ℝ)) = (planeDotInt a x : ℝ) := by
  simp only [planeDot, planeDotInt, Fin.sum_univ_four]
  push_cast
  rfl

private theorem plane_gcd (A : Fin 4 → ℤ) (hA : ∃ i, A i ≠ 0) :
    ∃ g : ℤ, ∃ c : Fin 4 → ℤ, g ≠ 0 ∧ planeDotInt A c = g ∧ ∀ i, g ∣ A i := by
  let u : ℤ := (A 0).gcd (A 1)
  let v : ℤ := (A 2).gcd (A 3)
  let g : ℤ := u.gcd v
  let c : Fin 4 → ℤ := ![
    u.gcdA v * (A 0).gcdA (A 1), u.gcdA v * (A 0).gcdB (A 1),
    u.gcdB v * (A 2).gcdA (A 3), u.gcdB v * (A 2).gcdB (A 3)]
  have hgu : g ∣ u := Int.gcd_dvd_left _ _
  have hgv : g ∣ v := Int.gcd_dvd_right _ _
  have hdiv (i : Fin 4) : g ∣ A i := by
    fin_cases i
    · exact hgu.trans (Int.gcd_dvd_left _ _)
    · exact hgu.trans (Int.gcd_dvd_right _ _)
    · exact hgv.trans (Int.gcd_dvd_left _ _)
    · exact hgv.trans (Int.gcd_dvd_right _ _)
  refine ⟨g, c, ?_, ?_, hdiv⟩
  · rintro hg
    obtain ⟨i, hi⟩ := hA
    exact hi (by simpa [hg] using hdiv i)
  · have hu : u = A 0 * (A 0).gcdA (A 1) + A 1 * (A 0).gcdB (A 1) :=
      Int.gcd_eq_gcd_ab (A 0) (A 1)
    have hv : v = A 2 * (A 2).gcdA (A 3) + A 3 * (A 2).gcdB (A 3) :=
      Int.gcd_eq_gcd_ab (A 2) (A 3)
    calc
      planeDotInt A c = u.gcdA v * u + u.gcdB v * v := by
        simp [planeDotInt, Fin.sum_univ_four, c, hu, hv]
        ring
      _ = g := by
        dsimp only [g]
        rw [Int.gcd_eq_gcd_ab]
        ring

private theorem normalize_projection (A B : Fin 4 → ℤ) (hA : ∃ i, A i ≠ 0)
    (hA3 : A 3 = 0) (hB3 : B 3 ≠ 0) :
    ∃ a b : Fin 4 → ℤ,
      (∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q) ∧
      (∀ x : Fin 4 → ℝ, (planeDot a x = 0 ∧ planeDot b x = 0) ↔
        (planeDot A x = 0 ∧ planeDot B x = 0)) := by
  obtain ⟨g, c, hg, hc, hdiv⟩ := plane_gcd A hA
  let a (i : Fin 4) : ℤ := A i / g
  have ha (i : Fin 4) : g * a i = A i := by
    simpa only [mul_comm g] using Int.ediv_mul_cancel (hdiv i)
  have hac : planeDotInt a c = 1 := by
    apply mul_left_cancel₀ hg
    calc
      g * planeDotInt a c = planeDotInt A c := by
        simp only [planeDotInt, Finset.mul_sum, ← mul_assoc, ha]
      _ = g * 1 := by rw [hc, mul_one]
  let C : ℤ := planeDotInt B c
  let B' (i : Fin 4) : ℤ := B i - a i * C
  have hB' : ∃ i, B' i ≠ 0 := ⟨3, by simpa [B', a, hA3] using hB3⟩
  obtain ⟨h, e, hh, he, hdiv'⟩ := plane_gcd B' hB'
  let b (i : Fin 4) : ℤ := B' i / h
  have hb (i : Fin 4) : h * b i = B' i := by
    simpa only [mul_comm h] using Int.ediv_mul_cancel (hdiv' i)
  have hbc : planeDotInt b c = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    calc
      h * planeDotInt b c = planeDotInt B c - C * planeDotInt a c := by
        simp only [planeDotInt, Finset.mul_sum, ← mul_assoc, hb, B', sub_mul,
          Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hac, mul_one, sub_self]
  have hbe : planeDotInt b e = 1 := by
    apply mul_left_cancel₀ hh
    calc
      h * planeDotInt b e = planeDotInt B' e := by
        simp only [planeDotInt, Finset.mul_sum, ← mul_assoc, hb]
      _ = h * 1 := by rw [he, mul_one]
  let E : ℤ := planeDotInt a e
  let d (i : Fin 4) : ℤ := e i - E * c i
  have hd (f : Fin 4 → ℤ) : planeDotInt f d = planeDotInt f e - E * planeDotInt f c := by
    simp only [planeDotInt, d, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have had : planeDotInt a d = 0 := by rw [hd, hac, mul_one, sub_self]
  have hbd : planeDotInt b d = 1 := by rw [hd, hbe, hbc, mul_zero, sub_zero]
  refine ⟨a, b, ?_, fun x => ?_⟩
  · intro p q
    let z (i : Fin 4) := p * c i + q * d i
    have hz (f : Fin 4 → ℤ) : planeDotInt f z = p * planeDotInt f c + q * planeDotInt f d := by
      simp only [planeDotInt, z, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    exact ⟨z, by rw [hz, hac, had]; ring, by rw [hz, hbc, hbd]; ring⟩
  · have haR (i : Fin 4) : (g : ℝ) * (a i : ℝ) = (A i : ℝ) := by exact_mod_cast ha i
    have hbR (i : Fin 4) : (h : ℝ) * (b i : ℝ) = (B i : ℝ) - (a i : ℝ) * (C : ℝ) := by
      exact_mod_cast hb i
    have hsumA : (g : ℝ) * planeDot a x = planeDot A x := by
      simp only [planeDot, Finset.mul_sum, ← mul_assoc, haR]
    have hsumB : (h : ℝ) * planeDot b x = planeDot B x - (C : ℝ) * planeDot a x := by
      simp only [planeDot, Finset.mul_sum, ← mul_assoc, hbR, sub_mul, Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    constructor
    · rintro ⟨hax, hbx⟩
      rw [hax, mul_zero] at hsumA hsumB
      rw [hbx, mul_zero, sub_zero] at hsumB
      exact ⟨hsumA.symm, hsumB.symm⟩
    · rintro ⟨hAx, hBx⟩
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg
      have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
      rw [hAx] at hsumA
      have hz := (mul_eq_zero.mp hsumA).resolve_left hgR
      rw [hBx, hz, mul_zero, sub_zero] at hsumB
      exact ⟨hz, (mul_eq_zero.mp hsumB).resolve_left hhR⟩

private theorem pivot_projection (v w : Fin 4 → ℤ)
    (hD : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    ∃ a b : Fin 4 → ℤ,
      (∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q) ∧
      (∀ x : Fin 4 → ℝ, (planeDot a x = 0 ∧ planeDot b x = 0) ↔
        ∃ t u : ℝ, ∀ i, x i = t * (v i : ℝ) + u * (w i : ℝ)) := by
  let D : ℤ := v 0 * w 1 - v 1 * w 0
  let a0 (i : Fin 4) : ℤ := v 1 * w i - v i * w 1
  let a1 (i : Fin 4) : ℤ := v i * w 0 - v 0 * w i
  let A : Fin 4 → ℤ := ![a0 2, a1 2, D, 0]
  let B : Fin 4 → ℤ := ![a0 3, a1 3, 0, D]
  have hA2 : A 2 ≠ 0 := hD
  have hB3 : B 3 ≠ 0 := hD
  obtain ⟨a, b, hz, hab⟩ := normalize_projection A B ⟨2, hA2⟩ rfl hB3
  have hDR : (v 0 : ℝ) * (w 1 : ℝ) - (v 1 : ℝ) * (w 0 : ℝ) ≠ 0 := by exact_mod_cast hD
  refine ⟨a, b, hz, fun x => (hab x).trans ?_⟩
  simp only [planeDot, Fin.sum_univ_four, A, B]
  simp [a0, a1, D, Int.cast_sub, Int.cast_mul]
  constructor
  · rintro ⟨hx2, hx3⟩
    let d : ℝ := (v 0 : ℝ) * (w 1 : ℝ) - (v 1 : ℝ) * (w 0 : ℝ)
    let t : ℝ := (x 0 * (w 1 : ℝ) - x 1 * (w 0 : ℝ)) / d
    let u : ℝ := ((v 0 : ℝ) * x 1 - (v 1 : ℝ) * x 0) / d
    refine ⟨t, u, fun i => ?_⟩
    have hd : d ≠ 0 := hDR
    fin_cases i
    · change x 0 = t * (v 0 : ℝ) + u * (w 0 : ℝ)
      dsimp only [t, u]
      field_simp [hd]
      dsimp only [d]
      ring
    · change x 1 = t * (v 1 : ℝ) + u * (w 1 : ℝ)
      dsimp only [t, u]
      field_simp [hd]
      dsimp only [d]
      ring
    · change x 2 = t * (v 2 : ℝ) + u * (w 2 : ℝ)
      dsimp only [t, u]
      field_simp [hd]
      dsimp only [d]
      linear_combination hx2
    · change x 3 = t * (v 3 : ℝ) + u * (w 3 : ℝ)
      dsimp only [t, u]
      field_simp [hd]
      dsimp only [d]
      linear_combination hx3
  · rintro ⟨t, u, h⟩
    rw [h 0, h 1, h 2, h 3]
    constructor <;> ring

/-- The quotient by a rational plane can be represented by two integer rows that map
the integer lattice onto the plane lattice. -/
theorem exists_plane_projection (v : Fin 4 → ℕ) (w : Fin 4 → ℤ)
    (hv : 0 < v 0) (htrans : ¬ ∃ t : ℝ, ∀ i, (w i : ℝ) = t * (v i : ℝ)) :
    ∃ a b : Fin 4 → ℤ,
      (∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q) ∧
      (∀ x : Fin 4 → ℝ, (planeDot a x = 0 ∧ planeDot b x = 0) ↔
        ∃ t u : ℝ, ∀ i, x i = t * (v i : ℝ) + u * (w i : ℝ)) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, (v 0 : ℤ) * w j - (v j : ℤ) * w 0 ≠ 0 := by
    by_contra! h
    apply htrans
    have hvR : (v 0 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    refine ⟨(w 0 : ℝ) / (v 0 : ℝ), fun i => ?_⟩
    have hi : (v 0 : ℝ) * (w i : ℝ) - (v i : ℝ) * (w 0 : ℝ) = 0 := by exact_mod_cast h i
    calc
      (w i : ℝ) = ((v i : ℝ) * (w 0 : ℝ)) / (v 0 : ℝ) :=
        (eq_div_iff hvR).mpr (by nlinarith only [hi])
      _ = (w 0 : ℝ) / (v 0 : ℝ) * (v i : ℝ) := by ring
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hj (sub_self _)
  let e : Fin 4 ≃ Fin 4 := Equiv.swap 1 j
  have he0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm
  have he1 : e 1 = j := Equiv.swap_apply_left _ _
  have hD : (v (e 0) : ℤ) * w (e 1) - (v (e 1) : ℤ) * w (e 0) ≠ 0 := by
    rwa [he0, he1]
  obtain ⟨a, b, hz, hab⟩ := pivot_projection (fun i => (v (e i) : ℤ)) (fun i => w (e i)) hD
  refine ⟨a ∘ e.symm, b ∘ e.symm, ?_, fun x => ?_⟩
  · intro p q
    obtain ⟨z, hza, hzb⟩ := hz p q
    refine ⟨z ∘ e.symm, ?_, ?_⟩
    · exact (Equiv.sum_comp e.symm fun i => a i * z i).trans hza
    · exact (Equiv.sum_comp e.symm fun i => b i * z i).trans hzb
  · have heval (f : Fin 4 → ℤ) : planeDot (f ∘ e.symm) x = planeDot f (x ∘ e) := by
      symm
      simpa [planeDot, Function.comp_def] using
        (Equiv.sum_comp e fun i => (f (e.symm i) : ℝ) * x i)
    rw [heval, heval, hab]
    constructor
    · rintro ⟨t, u, h⟩
      exact ⟨t, u, fun i => by simpa using h (e.symm i)⟩
    · rintro ⟨t, u, h⟩
      exact ⟨t, u, fun i => by simpa using h (e i)⟩

/-- Covering the quotient by bounded coefficients gives coverage in the original
coordinates at the same bound. -/
theorem centeredPlane_of_planar_coverage
    (v : Fin 4 → ℕ) (w : Fin 4 → ℤ) (r : ℝ)
    (hv : 0 < v 0) (htrans : ¬ ∃ t : ℝ, ∀ i, (w i : ℝ) = t * (v i : ℝ))
    (hcover : ∀ a b : Fin 4 → ℤ,
      (∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q) →
      planeDotInt a (fun i => (v i : ℤ)) = 0 →
      planeDotInt b (fun i => (v i : ℤ)) = 0 →
      ∀ X Y : ℝ, ∃ p q : ℤ, ∃ c : Fin 4 → ℝ,
        (∀ i, |c i| ≤ r) ∧ X - (p : ℝ) = planeDot a c ∧ Y - (q : ℝ) = planeDot b c) :
    CenteredPlane v w r := by
  obtain ⟨a, b, hsurj, hker⟩ := exists_plane_projection v w hv htrans
  let vR (i : Fin 4) : ℝ := v i
  let vZ (i : Fin 4) : ℤ := v i
  have hvR := (hker vR).2 ⟨1, 0, fun i => by simp [vR]⟩
  have hvZ (f : Fin 4 → ℤ) (hf : planeDot f vR = 0) : planeDotInt f vZ = 0 := by
    have h : planeDot f vR = (planeDotInt f vZ : ℝ) := by
      simpa [vR, vZ] using planeDot_cast f vZ
    rw [h] at hf
    exact_mod_cast hf
  intro s
  obtain ⟨p, q, c, hc, hp, hq⟩ := hcover a b hsurj (hvZ a hvR.1) (hvZ b hvR.2)
    (planeDot a s) (planeDot b s)
  obtain ⟨z, hz1, hz2⟩ := hsurj p q
  let x (i : Fin 4) : ℝ := c i - s i + (z i : ℝ)
  have hsplit (f : Fin 4 → ℤ) :
      planeDot f x = planeDot f c - planeDot f s + (planeDotInt f z : ℝ) := by
    rw [← planeDot_cast]
    simp only [planeDot, x, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  obtain ⟨t, u, htu⟩ := (hker x).1
    ⟨by rw [hsplit, hz1]; linarith only [hp], by rw [hsplit, hz2]; linarith only [hq]⟩
  refine ⟨t, u, z, fun i => ?_⟩
  have hi : t * (v i : ℝ) + u * (w i : ℝ) + s i - (z i : ℝ) = c i := by
    have h := htu i
    dsimp only [x] at h
    linarith only [h]
  exact hi ▸ hc i

end Research
