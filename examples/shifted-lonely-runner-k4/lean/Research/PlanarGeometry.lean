import Mathlib.Tactic

namespace Research

private theorem round_four (x : ℝ) : ∃ n : ℤ, |x - 4 * (n : ℝ)| ≤ 2 := by
  refine ⟨⌊(x + 2) / 4⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [Int.floor_le ((x + 2) / 4)]
  · linarith [Int.lt_floor_add_one ((x + 2) / 4)]

/-- A covering criterion from the length of horizontal cross sections.
Coefficients range over `[-1, 1]` and the translation grid is `4ℤ × 4ℤ`. -/
theorem horizontal_cover_of_cross_section
    (A B C u v w : ℝ) (hA : 0 < A) (hAB : A ≤ B)
    (hdet : B ≤ |u * B - v * A|)
    (hslab : A * (2 * B / |u * B - v * A|) + max 0 (2 - C) ≤ A + B)
    (X Y : ℝ) :
    ∃ (nx ny : ℤ) (a b c d : ℝ),
      |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧ |d| ≤ 1 ∧
      X - 4 * (nx : ℝ) = a + u * b + v * c + w * d ∧
      Y - 4 * (ny : ℝ) = A * b + B * c + C * d := by
  have hB : 0 < B := hA.trans_le hAB
  let D := |u * B - v * A|
  have hD : 0 < D := hB.trans_le hdet
  let W := 2 * B / D
  have hW : 0 < W := div_pos (by positivity) hD
  have hW2 : W ≤ 2 := by
    apply (div_le_iff₀ hD).mpr
    change B ≤ D at hdet
    linarith
  obtain ⟨ny, hy⟩ := round_four Y
  let y := Y - 4 * (ny : ℝ)
  change |y| ≤ 2 at hy
  let H := max 2 C
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let d := y / H
  have hd : |d| ≤ 1 := by
    change |y / H| ≤ 1
    rw [abs_div, abs_of_pos hH]
    exact (div_le_one hH).mpr (hy.trans (le_max_left _ _))
  let η := y - C * d
  have hη : |η| ≤ max 0 (2 - C) := by
    rcases le_or_gt C 2 with h | h
    · have he : η = y * ((2 - C) / 2) := by
        dsimp only [η, d, H]
        rw [max_eq_left h]
        ring
      rw [he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (2 - C) / 2),
        max_eq_right (by linarith : 0 ≤ 2 - C)]
      have hbound := mul_le_mul_of_nonneg_right hy (by linarith : 0 ≤ (2 - C) / 2)
      linarith
    · have he : η = 0 := by
        dsimp only [η, d, H]
        rw [max_eq_right h.le, mul_div_cancel₀ _ (by linarith : C ≠ 0), sub_self]
      rw [he, abs_zero]
      exact le_max_left _ _
  have hlength : A * W + |η| ≤ A + B := by
    change A * W + max 0 (2 - C) ≤ A + B at hslab
    linarith
  let lo := max (-1) ((η - B) / A)
  let hi := min 1 ((η + B) / A)
  have hηlo := (abs_le.mp (le_refl |η|)).1
  have hηhi := (abs_le.mp (le_refl |η|)).2
  have hwidth : lo + W ≤ hi := by
    dsimp only [lo, hi]
    rw [le_min_iff]
    constructor
    · apply le_sub_iff_add_le.mp
      apply max_le
      · linarith
      · apply (div_le_iff₀ hA).mpr
        nlinarith
    · apply le_sub_iff_add_le.mp
      apply max_le
      · rw [le_sub_iff_add_le]
        apply (le_div_iff₀ hA).mpr
        nlinarith
      · have hstep : ((η - B) / A) + W ≤ (η + B) / A := by
          have hdelta : W ≤ (2 * B) / A := by
            apply (le_div_iff₀ hA).mpr
            nlinarith [mul_le_mul_of_nonneg_right hAB hW.le, mul_le_mul_of_nonneg_left hW2 hB.le]
          linarith [show (η + B) / A - (η - B) / A = (2 * B) / A by ring]
        exact le_sub_iff_add_le.mpr hstep
  have hlo : -1 ≤ lo := le_max_left _ _
  have hhi : hi ≤ 1 := min_le_left _ _
  let m := lo + W / 2
  let K := (u * B - v * A) / B
  have hKabs : |K| = D / B := by simp [K, D, abs_div, abs_of_pos hB]
  have hKpos : 0 < |K| := by rw [hKabs]; exact div_pos hD hB
  have hK : K ≠ 0 := by intro he; rw [he, abs_zero] at hKpos; exact (lt_irrefl 0) hKpos
  let center := u * m + v * ((η - A * m) / B) + w * d
  obtain ⟨nx, hx⟩ := round_four (X - center)
  let r := (X - center - 4 * (nx : ℝ)) / 2
  have hr : |r| ≤ 1 := by
    change |(X - center - 4 * (nx : ℝ)) / 2| ≤ 1
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_one (by norm_num : (0 : ℝ) < 2)).mpr hx
  let δ := r / K
  have hδ : |δ| ≤ W / 2 := by
    change |r / K| ≤ W / 2
    rw [abs_div, hKabs]
    apply (div_le_iff₀ (div_pos hD hB)).mpr
    have hid : W / 2 * (D / B) = 1 := by
      dsimp only [W]
      field_simp
    rwa [hid]
  let b := m + δ
  let c := (η - A * b) / B
  have hbLo : lo ≤ b := by
    have h := (abs_le.mp hδ).1
    dsimp only [b, m]
    linarith
  have hbHi : b ≤ hi := by
    have h := (abs_le.mp hδ).2
    dsimp only [b, m]
    linarith
  have hb : |b| ≤ 1 := abs_le.mpr ⟨hlo.trans hbLo, hbHi.trans hhi⟩
  have hc : |c| ≤ 1 := by
    have h1 : (η - B) / A ≤ b := (le_max_right _ _).trans hbLo
    have h2 : b ≤ (η + B) / A := hbHi.trans (min_le_right _ _)
    have h3 := (div_le_iff₀ hA).mp h1
    have h4 := (le_div_iff₀ hA).mp h2
    apply abs_le.mpr
    change -1 ≤ (η - A * b) / B ∧ (η - A * b) / B ≤ 1
    constructor
    · apply (le_div_iff₀ hB).mpr
      nlinarith
    · apply (div_le_iff₀ hB).mpr
      nlinarith
  refine ⟨nx, ny, r, b, c, d, hr, hb, hc, hd, ?_, ?_⟩
  · have hdisp : u * b + v * c + w * d = center + K * δ := by
      dsimp only [b, c, center, K]
      field_simp; ring
    have hcancel : K * δ = r := by
      dsimp only [δ]
      rw [mul_div_cancel₀ _ hK]
    rw [show r + u * b + v * c + w * d = r + (u * b + v * c + w * d) by ring,
      hdisp, hcancel]
    dsimp only [r]
    ring
  · change y = A * b + B * c + C * d
    dsimp only [c]
    rw [mul_div_cancel₀ _ hB.ne']
    dsimp only [η]
    ring

end Research
