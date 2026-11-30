import Mathlib.Tactic

namespace Research

/-- The oriented determinant of two of the planar integer generators. -/
def planarMinor (g : Fin 4 → ℤ × ℤ) (i j : Fin 4) : ℤ :=
  (g i).1 * (g j).2 - (g i).2 * (g j).1

private theorem minor_abs_comm (g : Fin 4 → ℤ × ℤ) (i j : Fin 4) :
    |planarMinor g i j| = |planarMinor g j i| := by
  unfold planarMinor
  rw [mul_comm (g j).1, mul_comm (g j).2]
  exact abs_sub_comm _ _

private theorem minor_cross_relation (g : Fin 4 → ℤ × ℤ) (i j k l : Fin 4) :
    planarMinor g i l * planarMinor g j k =
      planarMinor g i k * planarMinor g j l - planarMinor g i j * planarMinor g k l := by
  unfold planarMinor
  ring

private theorem selection_inequality {A B C D : ℤ} (hA : 0 < A) (hAB : A ≤ B) (hBD : B ≤ D)
    (hC : 0 < C) (hgood : 2 ≤ C ∨ A < D) :
    2 * A * B + max 0 (2 - C) * D ≤ (A + B) * D := by
  by_cases hC₂ : 2 ≤ C
  · rw [max_eq_left (by omega : 2 - C ≤ 0)]
    have h₁ := mul_nonneg hA.le (sub_nonneg.mpr hBD)
    have h₂ := mul_nonneg (hA.le.trans hAB) (sub_nonneg.mpr (hAB.trans hBD))
    nlinarith
  have he : C = 1 := by omega
  have hAD : A < D := hgood.resolve_left hC₂
  have hD : 0 ≤ D := hA.le.trans (hAB.trans hBD)
  rw [he]
  have hmax : max (0 : ℤ) (2 - 1) = 1 := by decide
  rw [hmax, one_mul]
  by_cases hlt : A < B
  · have h₁ := mul_le_mul_of_nonneg_left hBD (show 0 ≤ 2 * A by omega)
    have h₂ := mul_le_mul_of_nonneg_right (show 2 * A + 1 ≤ A + B by omega) hD
    nlinarith
  · have hab : B = A := by omega
    subst B
    have h := mul_nonneg (show 0 ≤ 2 * A - 1 by omega) (show 0 ≤ D - (A + 1) by omega)
    nlinarith

private theorem distinct_index_order (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ e : Fin 4 ≃ Fin 4, e 0 = i ∧ e 1 = j ∧ e 2 = k ∧ e 3 = l := by
  let f : Fin 4 → Fin 4 := ![i, j, k, l]
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp_all [f, Ne.symm hij, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  exact ⟨e, rfl, rfl, rfl, rfl⟩

private theorem selection_of_pivot (g : Fin 4 → ℤ × ℤ)
    (hnonzero : ∀ i j, i ≠ j → planarMinor g i j ≠ 0)
    (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hmax : ∀ a b, |planarMinor g a b| ≤ |planarMinor g j k|)
    (hgood : 2 ≤ |planarMinor g i l| ∨ min |planarMinor g i j| |planarMinor g i k| <
      |planarMinor g j k|) :
    ∃ e : Fin 4 ≃ Fin 4,
      let A := |planarMinor g (e 0) (e 1)|
      let B := |planarMinor g (e 0) (e 2)|
      let C := |planarMinor g (e 0) (e 3)|
      let D := |planarMinor g (e 1) (e 2)|
      0 < A ∧ A ≤ B ∧ B ≤ D ∧ 2 * A * B + max 0 (2 - C) * D ≤ (A + B) * D := by
  have hC := abs_pos.mpr (hnonzero i l hil)
  rcases le_total |planarMinor g i j| |planarMinor g i k| with h | h
  · obtain ⟨e, h₀, h₁, h₂, h₃⟩ := distinct_index_order i j k l hij hik hil hjk hjl hkl
    refine ⟨e, ?_⟩
    simp only [h₀, h₁, h₂, h₃]
    have hA := abs_pos.mpr (hnonzero i j hij)
    have hBD := hmax i k
    rw [min_eq_left h] at hgood
    exact ⟨hA, h, hBD, selection_inequality hA h hBD hC hgood⟩
  · obtain ⟨e, h₀, h₁, h₂, h₃⟩ := distinct_index_order i k j l hik hij hil hjk.symm hkl hjl
    refine ⟨e, ?_⟩
    simp only [h₀, h₁, h₂, h₃, minor_abs_comm g k j]
    have hA := abs_pos.mpr (hnonzero i k hik)
    have hBD := hmax i j
    rw [min_eq_right h] at hgood
    exact ⟨hA, h, hBD, selection_inequality hA h hBD hC hgood⟩

/-- A maximal determinant pair admits an ordering that satisfies the planar covering
inequality. The Plücker relation rules out simultaneous failure at both remaining pivots. -/
theorem exists_planar_selection (g : Fin 4 → ℤ × ℤ)
    (hnonzero : ∀ i j, i ≠ j → planarMinor g i j ≠ 0) :
    ∃ e : Fin 4 ≃ Fin 4,
      let A := |planarMinor g (e 0) (e 1)|
      let B := |planarMinor g (e 0) (e 2)|
      let C := |planarMinor g (e 0) (e 3)|
      let D := |planarMinor g (e 1) (e 2)|
      0 < A ∧ A ≤ B ∧ B ≤ D ∧ 2 * A * B + max 0 (2 - C) * D ≤ (A + B) * D := by
  obtain ⟨⟨j, k⟩, _, hmax'⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin 4 × Fin 4 => |planarMinor g p.1 p.2|) ⟨(0, 1), Finset.mem_univ _⟩
  let D := |planarMinor g j k|
  have hmax (a b : Fin 4) : |planarMinor g a b| ≤ D :=
    hmax' (a, b) (Finset.mem_univ _)
  have hD : 0 < D := (abs_pos.mpr (hnonzero 0 1 (by decide))).trans_le (hmax 0 1)
  have hjk : j ≠ k := by
    rintro rfl
    simp [D, planarMinor, mul_comm] at hD
  let s := ((Finset.univ : Finset (Fin 4)).erase j).erase k
  have hk : k ∈ (Finset.univ : Finset (Fin 4)).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ _⟩
  have hs : 1 < s.card := by
    dsimp only [s]
    rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem (Finset.mem_univ j)]
    decide
  obtain ⟨i, hi, l, hl, hil⟩ := Finset.one_lt_card.mp hs
  have hik := (Finset.mem_erase.mp hi).1
  have hij := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  have hlk := (Finset.mem_erase.mp hl).1
  have hlj := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
  by_cases hi' : 2 ≤ |planarMinor g i l| ∨ min |planarMinor g i j| |planarMinor g i k| < D
  · exact selection_of_pivot g hnonzero i j k l hij hik hil hjk hlj.symm hlk.symm hmax hi'
  by_cases hl' : 2 ≤ |planarMinor g l i| ∨ min |planarMinor g l j| |planarMinor g l k| < D
  · exact selection_of_pivot g hnonzero l j k i hlj hlk hil.symm hjk hij.symm hik.symm hmax hl'
  exfalso
  push Not at hi' hl'
  have hc : |planarMinor g i l| = 1 := by
    have := abs_pos.mpr (hnonzero i l hil)
    omega
  have hij' : |planarMinor g i j| = D :=
    le_antisymm (hmax i j) (hi'.2.trans (min_le_left _ _))
  have hik' : |planarMinor g i k| = D :=
    le_antisymm (hmax i k) (hi'.2.trans (min_le_right _ _))
  have hjl' : |planarMinor g j l| = D := by
    rw [minor_abs_comm g j l]
    exact le_antisymm (hmax l j) (hl'.2.trans (min_le_left _ _))
  have hkl' : |planarMinor g k l| = D := by
    rw [minor_abs_comm g k l]
    exact le_antisymm (hmax l k) (hl'.2.trans (min_le_right _ _))
  let p := planarMinor g i k * planarMinor g j l
  let q := planarMinor g i j * planarMinor g k l
  have hp : |p| = D * D := by
    dsimp only [p]
    rw [abs_mul, hik', hjl']
  have hq : |q| = D * D := by
    dsimp only [q]
    rw [abs_mul, hij', hkl']
  have hdiff : |p - q| = D := by
    change |planarMinor g i k * planarMinor g j l - planarMinor g i j * planarMinor g k l| = D
    rw [← minor_cross_relation g i j k l, abs_mul, hc, one_mul]
  rcases abs_eq_abs.mp (hp.trans hq.symm) with he | he
  · rw [he, sub_self, abs_zero] at hdiff
    omega
  · have hcalc : p - q = 2 * p := by linarith
    rw [hcalc, abs_mul, hp, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at hdiff
    have h := mul_nonneg hD.le (show 0 ≤ D - 1 by omega)
    nlinarith

end Research
