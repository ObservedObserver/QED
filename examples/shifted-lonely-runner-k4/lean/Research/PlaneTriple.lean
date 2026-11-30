import Research.PlaneQuotient

namespace Research

private def goodQuarter (x : ℝ) : Prop := ∃ z : ℤ, |x - (z : ℝ)| ≤ 1 / 4

private theorem quarter_half_pair (p q : ℝ) (n : ℤ) (h : q = p + 1 / 2 + (n : ℝ)) :
    goodQuarter p ∨ goodQuarter q := by
  let z : ℤ := ⌊p⌋
  have hlo : (z : ℝ) ≤ p := Int.floor_le p
  have hhi : p < (z : ℝ) + 1 := Int.lt_floor_add_one p
  by_cases hlow : p - (z : ℝ) ≤ 1 / 4
  · exact Or.inl ⟨z, abs_le.mpr ⟨by linarith, hlow⟩⟩
  by_cases hhigh : 3 / 4 ≤ p - (z : ℝ)
  · refine Or.inl ⟨z + 1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith
  · refine Or.inr ⟨z + 1 + n, abs_le.mpr ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith

/-- Three runners at speeds 1, 2, and 3 can simultaneously come within one quarter
of their target integer translates. -/
theorem centered_three_123 (s₀ s₁ s₂ : ℝ) :
    ∃ t : ℝ, ∃ z₀ z₁ z₂ : ℤ,
      |t + s₀ - (z₀ : ℝ)| ≤ 1 / 4 ∧
      |2 * t + s₁ - (z₁ : ℝ)| ≤ 1 / 4 ∧
      |3 * t + s₂ - (z₂ : ℝ)| ≤ 1 / 4 := by
  let p : ℝ := -s₀ - 1 / 4
  have first (t : ℝ) (hlo : p ≤ t) (hhi : t ≤ p + 1 / 2) : goodQuarter (t + s₀) := by
    refine ⟨0, abs_le.mpr ⟨?_, ?_⟩⟩ <;> push_cast <;> dsimp only [p] at hlo hhi <;> linarith
  have choose (u v : ℝ) (n : ℤ)
      (hu₀ : goodQuarter (u + s₀)) (hu₁ : goodQuarter (2 * u + s₁))
      (hv₀ : goodQuarter (v + s₀)) (hv₁ : goodQuarter (2 * v + s₁))
      (hn : 3 * v + s₂ = (3 * u + s₂) + 1 / 2 + (n : ℝ)) :
      ∃ t : ℝ, ∃ z₀ z₁ z₂ : ℤ,
        |t + s₀ - (z₀ : ℝ)| ≤ 1 / 4 ∧
        |2 * t + s₁ - (z₁ : ℝ)| ≤ 1 / 4 ∧
        |3 * t + s₂ - (z₂ : ℝ)| ≤ 1 / 4 := by
    rcases quarter_half_pair (3 * u + s₂) (3 * v + s₂) n hn with ⟨z₂, hz₂⟩ | ⟨z₂, hz₂⟩
    · obtain ⟨z₀, hz₀⟩ := hu₀
      obtain ⟨z₁, hz₁⟩ := hu₁
      exact ⟨u, z₀, z₁, z₂, hz₀, hz₁, hz₂⟩
    · obtain ⟨z₀, hz₀⟩ := hv₀
      obtain ⟨z₁, hz₁⟩ := hv₁
      exact ⟨v, z₀, z₁, z₂, hz₀, hz₁, hz₂⟩
  by_cases hp : goodQuarter (2 * p + s₁)
  · have hmate : goodQuarter (2 * (p + 1 / 2) + s₁) := by
      obtain ⟨z, hz⟩ := hp
      refine ⟨z + 1, ?_⟩
      convert hz using 2
      push_cast
      ring
    exact choose p (p + 1 / 2) 1 (first p le_rfl (by linarith)) hp
      (first _ (by linarith) le_rfl) hmate (by push_cast; ring)
  · let z : ℤ := ⌊2 * p + s₁⌋
    let x : ℝ := 2 * p + s₁ - (z : ℝ)
    have hnonneg : 0 ≤ x := by
      dsimp only [x, z]
      linarith only [Int.floor_le (2 * p + s₁)]
    have hlt : x < 1 := by
      dsimp only [x, z]
      linarith only [Int.lt_floor_add_one (2 * p + s₁)]
    have hlow : 1 / 4 < x := by
      by_contra! h
      exact hp ⟨z, abs_le.mpr ⟨by linarith, h⟩⟩
    have hhigh : x < 3 / 4 := by
      by_contra! h
      apply hp
      refine ⟨z + 1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> push_cast <;> dsimp only [x] at h hlt <;> linarith
    let u : ℝ := p + (3 / 4 - x) / 2
    let v : ℝ := u + 1 / 6
    have hu₀ : goodQuarter (u + s₀) := first _ (by dsimp [u]; linarith) (by dsimp [u]; linarith)
    have hv₀ : goodQuarter (v + s₀) := first _ (by dsimp [u, v]; linarith) (by dsimp [u, v]; linarith)
    have hu₁ : goodQuarter (2 * u + s₁) := by
      refine ⟨z + 1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> push_cast <;> dsimp only [u, x] <;> linarith
    have hv₁ : goodQuarter (2 * v + s₁) := by
      refine ⟨z + 1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> push_cast <;> dsimp only [u, v, x] <;> linarith
    exact choose u v 0 hu₀ hu₁ hv₀ hv₁ (by push_cast; dsimp [v]; ring)

/-- The determinant of two columns of the planar projection. -/
def planeMinor (a b : Fin 4 → ℤ) (i j : Fin 4) : ℤ := a i * b j - a j * b i

private theorem triple_123_weights (a b : Fin 4 → ℤ) (v : Fin 4 → ℕ) (k : ℕ)
    (hk : 0 < k) (hv : 0 < v 0)
    (ha3 : a 3 = 0) (hb3 : b 3 = 0)
    (ha : planeDotInt a (fun i => (v i : ℤ)) = 0)
    (hb : planeDotInt b (fun i => (v i : ℤ)) = 0)
    (hd12 : (planeMinor a b 1 2).natAbs = k)
    (hd02 : (planeMinor a b 0 2).natAbs = 2 * k)
    (hd01 : (planeMinor a b 0 1).natAbs = 3 * k) :
    a 0 + 2 * a 1 + 3 * a 2 = 0 ∧ b 0 + 2 * b 1 + 3 * b 2 = 0 := by
  simp only [planeDotInt, Fin.sum_univ_four, ha3, hb3, zero_mul, add_zero] at ha hb
  have h1 : planeMinor a b 1 2 * (v 1 : ℤ) = -(planeMinor a b 0 2) * (v 0 : ℤ) := by
    unfold planeMinor
    linear_combination b 2 * ha - a 2 * hb
  have h2 : planeMinor a b 1 2 * (v 2 : ℤ) = planeMinor a b 0 1 * (v 0 : ℤ) := by
    unfold planeMinor
    linear_combination a 1 * hb - b 1 * ha
  have hn1 := congrArg Int.natAbs h1
  have hn2 := congrArg Int.natAbs h2
  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, hd12, hd02, hd01] at hn1 hn2
  have hv1 : v 1 = 2 * v 0 := Nat.eq_of_mul_eq_mul_left hk (by
    calc
      k * v 1 = (2 * k) * v 0 := hn1
      _ = k * (2 * v 0) := by ring)
  have hv2 : v 2 = 3 * v 0 := Nat.eq_of_mul_eq_mul_left hk (by
    calc
      k * v 2 = (3 * k) * v 0 := hn2
      _ = k * (3 * v 0) := by ring)
  have hv1' : (v 1 : ℤ) = 2 * (v 0 : ℤ) := by exact_mod_cast hv1
  have hv2' : (v 2 : ℤ) = 3 * (v 0 : ℤ) := by exact_mod_cast hv2
  have hv' : (v 0 : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [hv1', hv2'] at ha hb
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left hv'
    linear_combination ha
  · apply (mul_eq_zero.mp ?_).resolve_left hv'
    linear_combination hb

/-- A planar projection with a zero column and minors in the ratio 1, 2, 3
inherits quarter-radius coverage from the three-speed instance. -/
theorem planar_coverage_of_zero_column_triple_123
    (a b : Fin 4 → ℤ) (v : Fin 4 → ℕ) (k : ℕ)
    (hk : 0 < k) (hv : 0 < v 0)
    (ha3 : a 3 = 0) (hb3 : b 3 = 0)
    (ha : planeDotInt a (fun i => (v i : ℤ)) = 0)
    (hb : planeDotInt b (fun i => (v i : ℤ)) = 0)
    (h12 : (planeMinor a b 1 2).natAbs = k)
    (h02 : (planeMinor a b 0 2).natAbs = 2 * k)
    (h01 : (planeMinor a b 0 1).natAbs = 3 * k)
    (hsurj : ∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q)
    (X Y : ℝ) :
    ∃ p q : ℤ, ∃ c : Fin 4 → ℝ,
      (∀ i, |c i| ≤ 1 / 4) ∧ X - (p : ℝ) = planeDot a c ∧ Y - (q : ℝ) = planeDot b c := by
  obtain ⟨haW, hbW⟩ := triple_123_weights a b v k hk hv ha3 hb3 ha hb h12 h02 h01
  obtain ⟨C, hC1, hC2⟩ := hsurj 1 0
  obtain ⟨D, hD1, hD2⟩ := hsurj 0 1
  let s (i : Fin 4) : ℝ := X * (C i : ℝ) + Y * (D i : ℝ)
  have hdot (f : Fin 4 → ℤ) :
      planeDot f s = X * (planeDotInt f C : ℝ) + Y * (planeDotInt f D : ℝ) := by
    simp only [planeDot, planeDotInt, Fin.sum_univ_four, s]
    push_cast
    ring
  have hsA : planeDot a s = X := by rw [hdot, hC1, hD1]; push_cast; ring
  have hsB : planeDot b s = Y := by rw [hdot, hC2, hD2]; push_cast; ring
  obtain ⟨t, z₀, z₁, z₂, hz₀, hz₁, hz₂⟩ := centered_three_123 (s 0) (s 1) (s 2)
  let z : Fin 4 → ℤ := ![z₀, z₁, z₂, 0]
  let c : Fin 4 → ℝ := ![
    t + s 0 - (z₀ : ℝ), 2 * t + s 1 - (z₁ : ℝ), 3 * t + s 2 - (z₂ : ℝ), 0]
  have hc (i : Fin 4) : |c i| ≤ 1 / 4 := by
    fin_cases i
    · exact hz₀
    · exact hz₁
    · exact hz₂
    · change |(0 : ℝ)| ≤ 1 / 4
      norm_num
  have hdot' (f : Fin 4 → ℤ) (hf3 : f 3 = 0) (hf : f 0 + 2 * f 1 + 3 * f 2 = 0) :
      planeDot f s - (planeDotInt f z : ℝ) = planeDot f c := by
    have hfR : (f 0 : ℝ) + 2 * (f 1 : ℝ) + 3 * (f 2 : ℝ) = 0 := by exact_mod_cast hf
    simp [planeDot, planeDotInt, Fin.sum_univ_four, c, z, hf3]
    linear_combination -t * hfR
  exact ⟨planeDotInt a z, planeDotInt b z, c, hc,
    hsA ▸ hdot' a ha3 haW, hsB ▸ hdot' b hb3 hbW⟩

/-- The exceptional triple theorem with its columns in any order. -/
theorem planar_coverage_of_permuted_zero_column_triple_123
    (a b : Fin 4 → ℤ) (v : Fin 4 → ℕ) (e : Fin 4 ≃ Fin 4) (k : ℕ)
    (hk : 0 < k) (hv : 0 < v (e 0))
    (ha3 : a (e 3) = 0) (hb3 : b (e 3) = 0)
    (ha : planeDotInt a (fun i => (v i : ℤ)) = 0)
    (hb : planeDotInt b (fun i => (v i : ℤ)) = 0)
    (h12 : (planeMinor a b (e 1) (e 2)).natAbs = k)
    (h02 : (planeMinor a b (e 0) (e 2)).natAbs = 2 * k)
    (h01 : (planeMinor a b (e 0) (e 1)).natAbs = 3 * k)
    (hsurj : ∀ p q : ℤ, ∃ z : Fin 4 → ℤ, planeDotInt a z = p ∧ planeDotInt b z = q)
    (X Y : ℝ) :
    ∃ p q : ℤ, ∃ c : Fin 4 → ℝ,
      (∀ i, |c i| ≤ 1 / 4) ∧ X - (p : ℝ) = planeDot a c ∧ Y - (q : ℝ) = planeDot b c := by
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
  obtain ⟨p, q, c, hc, hX, hY⟩ := planar_coverage_of_zero_column_triple_123 A B V k hk hv
    ha3 hb3 hAz hBz h12 h02 h01 hsurj' X Y
  have hd (f : Fin 4 → ℤ) : planeDot (f ∘ e) c = planeDot f (c ∘ e.symm) := by
    simpa [planeDot, Function.comp_def] using (Equiv.sum_comp e fun i => (f i : ℝ) * c (e.symm i))
  exact ⟨p, q, c ∘ e.symm, fun i => hc (e.symm i), hX.trans (hd a), hY.trans (hd b)⟩

end Research
