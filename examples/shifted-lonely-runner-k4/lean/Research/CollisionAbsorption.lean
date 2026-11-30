import Research.Gate

namespace Research

/-- A three-coordinate cyclic cover obtained by omitting one runner. -/
def CyclicCoverageExcept (p : ℕ) (v : Fin 4 → ZMod p) (i : Fin 4) : Prop :=
  ∀ z : Fin 4 → ZMod p, ∃ k : ZMod p,
    ∀ j : Fin 4, j ≠ i → badLength p ≤ (k * v j + z j).val

theorem CyclicCoverageExcept.of_succAbove {p : ℕ} {v : Fin 4 → ZMod p} (i : Fin 4)
    (h : ∀ z : Fin 3 → ZMod p, ∃ k : ZMod p,
      ∀ j : Fin 3, badLength p ≤ (k * v (i.succAbove j) + z j).val) :
    CyclicCoverageExcept p v i := by
  intro z
  obtain ⟨k, hk⟩ := h (z ∘ i.succAbove)
  refine ⟨k, fun j hj => ?_⟩
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
  exact hk a

private def fifthGood (x : ℝ) : Prop := ∀ m : ℤ, (1 / 5 : ℝ) ≤ |x - (m : ℝ)|

private theorem fifthGood_of_interval {x : ℝ} (z : ℤ)
    (hlo : (1 / 5 : ℝ) ≤ x - (z : ℝ)) (hhi : x - (z : ℝ) ≤ 4 / 5) :
    fifthGood x := by
  intro m
  rcases le_or_gt m z with hm | hm
  · have hmR : (m : ℝ) ≤ z := by exact_mod_cast hm
    rw [abs_of_nonneg] <;> linarith
  · have hz : z + 1 ≤ m := by omega
    have hzR : (z : ℝ) + 1 ≤ m := by exact_mod_cast hz
    rw [abs_of_nonpos] <;> linarith

private theorem fifthGood_add_int {x : ℝ} (h : fifthGood x) (z : ℤ) :
    fifthGood (x + (z : ℝ)) := by
  intro m
  have hm := h (m - z)
  push_cast at hm
  convert hm using 2
  ring

private theorem fifthGood_neg {x : ℝ} (h : fifthGood x) : fifthGood (-x) := by
  intro m
  have hm := h (-m)
  push_cast at hm
  rw [show -x - (m : ℝ) = -(x - -(m : ℝ)) by ring, abs_neg]
  exact hm

private theorem fifthGood_signed {x : ℝ} (h : fifthGood x) (sign : ℤ)
    (hsign : sign = 1 ∨ sign = -1) : fifthGood ((sign : ℝ) * x) := by
  rcases hsign with rfl | rfl
  · simpa using h
  · simpa using fifthGood_neg h

private theorem fifthGood_sample (p : ℕ) [NeZero p] (v : ℕ) (s : ℝ) (k : ZMod p)
    (h : badLength p ≤ (k * (v : ZMod p) + (⌊(p : ℝ) * (s + 1 / 5)⌋ : ZMod p)).val) :
    fifthGood ((k.val : ℝ) / (p : ℝ) * (v : ℝ) + s) := by
  let x : ℝ := (p : ℝ) * (s + 1 / 5)
  let y : ℤ := (k.val : ℤ) * (v : ℤ) + ⌊x⌋
  let z : ℤ := y / (p : ℤ)
  let r : ℤ := y % (p : ℤ)
  let t : ℝ := (k.val : ℝ) / (p : ℝ)
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hy : (y : ZMod p) = k * (v : ZMod p) + (⌊x⌋ : ZMod p) := by simp [y]
  have hr : ((k * (v : ZMod p) + (⌊x⌋ : ZMod p)).val : ℤ) = r := by
    rw [← hy, ZMod.val_intCast]
  have hnat : 2 * p ≤ 5 * badLength p := by unfold badLength; omega
  have hbound := hnat.trans (Nat.mul_le_mul_left 5 h)
  have hlo : (2 : ℝ) * p ≤ 5 * (r : ℝ) := by
    have hh : (2 : ℤ) * p ≤ 5 * r := by rw [← hr]; exact_mod_cast hbound
    exact_mod_cast hh
  have hhi : (r : ℝ) + 1 ≤ p := by
    have hlt : r < (p : ℤ) := Int.emod_lt_of_pos y hpZ
    exact_mod_cast (show r + 1 ≤ (p : ℤ) by omega)
  have hdecomp : (y : ℝ) = (p : ℝ) * (z : ℝ) + (r : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod y (p : ℤ)).symm
  have hyR : (y : ℝ) = (k.val : ℝ) * (v : ℝ) + (⌊x⌋ : ℝ) := by simp [y]
  have htime : (p : ℝ) * t = k.val := by dsimp [t]; field_simp
  have hscaled : (p : ℝ) * (t * (v : ℝ) + s - (z : ℝ) + 1 / 5) =
      (r : ℝ) + x - (⌊x⌋ : ℝ) := by
    calc
      _ = (p : ℝ) * t * (v : ℝ) + x - (p : ℝ) * (z : ℝ) := by dsimp [x]; ring
      _ = _ := by rw [htime]; linarith
  apply fifthGood_of_interval z
  · apply (le_of_mul_le_mul_left · hpR)
    linarith [Int.floor_le x]
  · apply (le_of_mul_le_mul_left · hpR)
    linarith [Int.lt_floor_add_one x]

private theorem sample_of_cyclicCoverageExcept (p : ℕ) [NeZero p] (v : Fin 4 → ℕ)
    (i : Fin 4) (h : CyclicCoverageExcept p (fun j => (v j : ZMod p)) i) (s : Fin 4 → ℝ) :
    ∃ k : ZMod p, ∀ j : Fin 4, j ≠ i →
      fifthGood ((k.val : ℝ) / (p : ℝ) * (v j : ℝ) + s j) := by
  obtain ⟨k, hk⟩ := h (fun j => (⌊(p : ℝ) * (s j + 1 / 5)⌋ : ZMod p))
  exact ⟨k, fun j hj => fifthGood_sample p (v j) (s j) k (hk j hj)⟩

private theorem sample_integral_difference (p : ℕ) [NeZero p] (k : ZMod p) (d n : ℤ)
    (hn : d = (p : ℤ) * n) :
    (k.val : ℝ) / (p : ℝ) * (d : ℝ) = ((k.val : ℤ) * n : ℤ) := by
  have hnr : (d : ℝ) = (p : ℝ) * (n : ℝ) := by exact_mod_cast hn
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [hnr]
  push_cast
  field_simp

/-- A zero speed residue allows the omitted runner to stay at phase one-half
through all the sampled times after translating the time origin. -/
theorem shifted_of_cyclic_except_zero (p : ℕ) [NeZero p] (v : Fin 4 → ℕ)
    (i : Fin 4) (hpos : 0 < v i) (hmod : (v i : ZMod p) = 0)
    (hgate : CyclicCoverageExcept p (fun j => (v j : ZMod p)) i) (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ j : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v j : ℝ) + s j - (m : ℝ)| := by
  let b : ℝ := (1 / 2 - s i) / (v i : ℝ)
  have hv : (v i : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hb : b * (v i : ℝ) + s i = 1 / 2 := by
    dsimp only [b]
    rw [div_mul_cancel₀ _ hv]
    ring
  have hdiv : (p : ℤ) ∣ (v i : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by exact_mod_cast hmod)
  obtain ⟨n, hn⟩ := hdiv
  obtain ⟨k, hk⟩ := sample_of_cyclicCoverageExcept p v i hgate
    (fun j => b * (v j : ℝ) + s j)
  let t : ℝ := b + (k.val : ℝ) / (p : ℝ)
  refine ⟨t, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    have hi : ((k.val : ℝ) / (p : ℝ)) * (v i : ℝ) = ((k.val : ℤ) * n : ℤ) := by
      simpa using sample_integral_difference p k (v i : ℤ) n hn
    have heq : t * (v i : ℝ) + s i = 1 / 2 + (((k.val : ℤ) * n : ℤ) : ℝ) := by
      dsimp only [t]
      linarith only [hb, hi]
    rw [heq]
    apply fifthGood_add_int
    exact fifthGood_of_interval 0 (by norm_num) (by norm_num)
  · have heq : t * (v j : ℝ) + s j =
        (k.val : ℝ) / (p : ℝ) * (v j : ℝ) + (b * (v j : ℝ) + s j) := by dsimp only [t]; ring
    rw [heq]
    exact hk j hj

/-- Signed equality of two residues allows the phase of the omitted runner to
agree with the retained runner at every sampled time, up to sign and an integer. -/
theorem shifted_of_cyclic_except_signed (p : ℕ) [NeZero p] (v : Fin 4 → ℕ)
    (hpos : ∀ j, 0 < v j) (hinj : Function.Injective v) (i j : Fin 4) (hji : j ≠ i)
    (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (hmod : (v i : ZMod p) = (sign : ZMod p) * (v j : ZMod p))
    (hgate : CyclicCoverageExcept p (fun a => (v a : ZMod p)) i) (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ a : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v a : ℝ) + s a - (m : ℝ)| := by
  let d : ℤ := (v i : ℤ) - sign * (v j : ℤ)
  have hd : (d : ℝ) = (v i : ℝ) - (sign : ℝ) * (v j : ℝ) := by simp [d]
  have hd0 : (d : ℝ) ≠ 0 := by
    rw [hd]
    rcases hsign with rfl | rfl
    · have hne : (v i : ℝ) ≠ (v j : ℝ) := by
        exact_mod_cast (fun h => hji (hinj h).symm : v i ≠ v j)
      simpa using sub_ne_zero.mpr hne
    · have hi : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hpos i
      have hj : (0 : ℝ) < (v j : ℝ) := by exact_mod_cast hpos j
      push_cast
      linarith
  have hcast : (d : ZMod p) = 0 := by simp [d, hmod]
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hcast
  let b : ℝ := ((sign : ℝ) * s j - s i) / (d : ℝ)
  have hb : b * (d : ℝ) = (sign : ℝ) * s j - s i := div_mul_cancel₀ _ hd0
  obtain ⟨k, hk⟩ := sample_of_cyclicCoverageExcept p v i hgate
    (fun a => b * (v a : ℝ) + s a)
  let t : ℝ := b + (k.val : ℝ) / (p : ℝ)
  have hgood (a : Fin 4) (ha : a ≠ i) : fifthGood (t * (v a : ℝ) + s a) := by
    have heq : t * (v a : ℝ) + s a =
        (k.val : ℝ) / (p : ℝ) * (v a : ℝ) + (b * (v a : ℝ) + s a) := by dsimp only [t]; ring
    rw [heq]
    exact hk a ha
  have heq : t * (v i : ℝ) + s i = (sign : ℝ) * (t * (v j : ℝ) + s j) +
      (((k.val : ℤ) * n : ℤ) : ℝ) := by
    have hstep := sample_integral_difference p k d n hn
    rw [hd] at hb hstep
    dsimp only [t]
    linear_combination hb + hstep
  refine ⟨t, fun a => ?_⟩
  by_cases ha : a = i
  · subst a
    rw [heq]
    exact fifthGood_add_int (fifthGood_signed (hgood j hji) sign hsign) _
  · exact hgood a ha

end Research
