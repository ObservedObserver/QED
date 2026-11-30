import Mathlib.Tactic

namespace Research

/-- Every translate of the trajectory approaches an integer vector in the sup norm. -/
def Centered {n : ℕ} (v : Fin n → ℕ) (r : ℝ) : Prop :=
  ∀ s : Fin n → ℝ, ∃ t : ℝ, ∃ z : Fin n → ℤ,
    ∀ i, |t * (v i : ℝ) + s i - (z i : ℝ)| ≤ r

/-- The corresponding condition for a trajectory with two independent time parameters. -/
def CenteredPlane {n : ℕ} (v : Fin n → ℕ) (w : Fin n → ℤ) (r : ℝ) : Prop :=
  ∀ s : Fin n → ℝ, ∃ t u : ℝ, ∃ z : Fin n → ℤ,
    ∀ i, |t * (v i : ℝ) + u * (w i : ℝ) + s i - (z i : ℝ)| ≤ r

theorem integer_rounding (x : ℝ) : ∃ z : ℤ, |x - (z : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [Int.floor_le (x + 1 / 2)]
  · linarith [Int.lt_floor_add_one (x + 1 / 2)]

theorem centered_implies_shifted {n : ℕ} {v : Fin n → ℕ} {r : ℝ}
    (h : Centered v r) (s : Fin n → ℝ) :
    ∃ t : ℝ, ∀ i : Fin n, ∀ m : ℤ, 1 / 2 - r ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  obtain ⟨t, z, hz⟩ := h (fun i => s i - 1 / 2)
  refine ⟨t, fun i m => ?_⟩
  have hi := abs_le.mp (hz i)
  rcases le_or_gt m (z i) with hm | hm
  · have hcast : (m : ℝ) ≤ (z i : ℝ) := by exact_mod_cast hm
    by_cases hr : r ≤ 1 / 2
    · rw [abs_of_nonneg] <;> linarith
    · linarith [abs_nonneg (t * (v i : ℝ) + s i - (m : ℝ))]
  · have hm' : z i + 1 ≤ m := by omega
    have hcast : (z i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm'
    by_cases hr : r ≤ 1 / 2
    · rw [abs_of_nonpos] <;> linarith
    · linarith [abs_nonneg (t * (v i : ℝ) + s i - (m : ℝ))]

/-- A transverse integer vector close to the line can be used for at most half a turn
in either direction, at a cost of half its approximation error. -/
theorem centered_of_approximate_period {n : ℕ} {v : Fin n → ℕ} {w : Fin n → ℤ}
    {r ε τ : ℝ} (h : CenteredPlane v w r)
    (hw : ∀ i, |(w i : ℝ) - τ * (v i : ℝ)| ≤ ε) :
    Centered v (r + ε / 2) := by
  intro s
  obtain ⟨t, u, z, hz⟩ := h s
  obtain ⟨k, hk⟩ := integer_rounding u
  refine ⟨t + (u - (k : ℝ)) * τ, fun i => z i - k * w i, fun i => ?_⟩
  push_cast
  have heq :
      (t + (u - (k : ℝ)) * τ) * (v i : ℝ) + s i - ((z i : ℝ) - (k : ℝ) * (w i : ℝ)) =
      (t * (v i : ℝ) + u * (w i : ℝ) + s i - (z i : ℝ)) -
        (u - (k : ℝ)) * ((w i : ℝ) - τ * (v i : ℝ)) := by ring
  rw [heq]
  calc
    _ ≤ |t * (v i : ℝ) + u * (w i : ℝ) + s i - (z i : ℝ)| +
          |(u - (k : ℝ)) * ((w i : ℝ) - τ * (v i : ℝ))| := by
      simpa using abs_sub_le
        (t * (v i : ℝ) + u * (w i : ℝ) + s i - (z i : ℝ)) 0
        ((u - (k : ℝ)) * ((w i : ℝ) - τ * (v i : ℝ)))
    _ ≤ r + ε / 2 := by
      rw [abs_mul]
      have hmul := mul_le_mul hk (hw i) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [hz i]

/-- Partition the fractional coordinates at the sampled times into equal bins. -/
theorem exists_approximate_period {n N : ℕ} (hN : 0 < N) (v : Fin (n + 1) → ℕ)
    (hlarge : N ^ n < v (Fin.last n)) :
    ∃ τ : ℝ, ∃ w : Fin (n + 1) → ℤ,
      0 < τ ∧ τ < 1 ∧
      (w (Fin.last n) : ℝ) = τ * (v (Fin.last n) : ℝ) ∧
      ∀ i, |(w i : ℝ) - τ * (v i : ℝ)| ≤ 1 / (N : ℝ) := by
  let a := v (Fin.last n)
  have ha : 0 < (a : ℝ) := by
    exact_mod_cast (show 0 < a from lt_of_le_of_lt (Nat.zero_le _) hlarge)
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  let pos (j : Fin a) (i : Fin (n + 1)) : ℝ := (j.val : ℝ) / (a : ℝ) * (v i : ℝ)
  let frac (j : Fin a) (i : Fin n) : ℝ := Int.fract (pos j i.castSucc)
  let bin (j : Fin a) (i : Fin n) : Fin N := by
    have hlow : 0 ≤ ⌊(N : ℝ) * frac j i⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hNR.le (Int.fract_nonneg _))
    have hhigh : ⌊(N : ℝ) * frac j i⌋ < (N : ℤ) := by
      apply Int.floor_lt.mpr
      push_cast
      have hfrac := Int.fract_lt_one (pos j i.castSucc)
      change frac j i < 1 at hfrac
      nlinarith
    exact ⟨⌊(N : ℝ) * frac j i⌋.toNat, by omega⟩
  obtain ⟨j, k, hjk, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by
    simpa [Fintype.card_fun] using hlarge)
  have close (i : Fin n) : |frac j i - frac k i| ≤ 1 / (N : ℝ) := by
    have hval := congrArg (fun f : Fin n → Fin N => (f i).val) heq
    change ⌊(N : ℝ) * frac j i⌋.toNat = ⌊(N : ℝ) * frac k i⌋.toNat at hval
    have hj0 := Int.floor_nonneg.mpr (mul_nonneg hNR.le (Int.fract_nonneg (pos j i.castSucc)))
    have hk0 := Int.floor_nonneg.mpr (mul_nonneg hNR.le (Int.fract_nonneg (pos k i.castSucc)))
    change 0 ≤ ⌊(N : ℝ) * frac j i⌋ at hj0
    change 0 ≤ ⌊(N : ℝ) * frac k i⌋ at hk0
    have hfloor : ⌊(N : ℝ) * frac j i⌋ = ⌊(N : ℝ) * frac k i⌋ := by omega
    have h1 := Int.floor_le ((N : ℝ) * frac j i)
    have h2 := Int.floor_le ((N : ℝ) * frac k i)
    have h3 := Int.lt_floor_add_one ((N : ℝ) * frac j i)
    have h4 := Int.lt_floor_add_one ((N : ℝ) * frac k i)
    rw [hfloor] at h1 h3
    rw [le_div_iff₀ hNR, ← abs_of_pos hNR, ← abs_mul, abs_le]
    constructor <;> nlinarith
  have build (p q : Fin a) (hpq : q.val < p.val)
      (hc : ∀ i, |frac p i - frac q i| ≤ 1 / (N : ℝ)) :
      ∃ τ : ℝ, ∃ w : Fin (n + 1) → ℤ,
        0 < τ ∧ τ < 1 ∧
        (w (Fin.last n) : ℝ) = τ * (v (Fin.last n) : ℝ) ∧
        ∀ i, |(w i : ℝ) - τ * (v i : ℝ)| ≤ 1 / (N : ℝ) := by
    let τ : ℝ := ((p.val : ℝ) - (q.val : ℝ)) / (a : ℝ)
    let w (i : Fin (n + 1)) : ℤ := ⌊pos p i⌋ - ⌊pos q i⌋
    have hpos_last (b : Fin a) : pos b (Fin.last n) = (b.val : ℝ) := by
      change (b.val : ℝ) / (a : ℝ) * (a : ℝ) = _
      field_simp
    have hw_last : (w (Fin.last n) : ℝ) = τ * (v (Fin.last n) : ℝ) := by
      simp only [w, Int.cast_sub, hpos_last, Int.floor_natCast]
      change (p.val : ℝ) - (q.val : ℝ) =
        (((p.val : ℝ) - (q.val : ℝ)) / (a : ℝ)) * (a : ℝ)
      field_simp
    refine ⟨τ, w, ?_, ?_, hw_last, fun i => ?_⟩
    · exact div_pos (sub_pos.mpr (by exact_mod_cast hpq)) ha
    · have hp : (p.val : ℝ) < (a : ℝ) := by exact_mod_cast p.isLt
      have hq : 0 ≤ (q.val : ℝ) := by positivity
      exact (div_lt_one ha).mpr (by linarith)
    · induction i using Fin.lastCases with
      | last =>
        rw [hw_last, sub_self, abs_zero]
        positivity
      | cast i =>
        have hid : (w i.castSucc : ℝ) - τ * (v i.castSucc : ℝ) = frac q i - frac p i := by
          simp only [w, τ, frac, pos, Int.fract, Int.cast_sub]
          ring
        rw [hid, abs_sub_comm]
        exact hc i
  have hneq : j.val ≠ k.val := by
    intro h
    exact hjk (Fin.ext h)
  rcases lt_or_gt_of_ne hneq with h | h
  · apply build k j h
    intro i
    rw [abs_sub_comm]
    exact close i
  · exact build j k h close

theorem normalize_four (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i)
    (hinj : Function.Injective v) :
    ∃ (d : ℕ) (u : Fin 4 → ℕ) (c : Fin 4 → ℤ),
      0 < d ∧ (∀ i, 0 < u i) ∧ Function.Injective u ∧
      (∀ i, d * u i = v i) ∧ (∑ i, c i * (u i : ℤ)) = 1 := by
  let a := (v 0).gcd (v 1)
  let b := (v 2).gcd (v 3)
  let d := a.gcd b
  let c : Fin 4 → ℤ := ![
    a.gcdA b * (v 0).gcdA (v 1), a.gcdA b * (v 0).gcdB (v 1),
    a.gcdB b * (v 2).gcdA (v 3), a.gcdB b * (v 2).gcdB (v 3)]
  let u (i : Fin 4) := v i / d
  have hd : 0 < d :=
    Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (hpos 0))
  have hdiv (i : Fin 4) : d ∣ v i := by
    have hda : d ∣ a := Nat.gcd_dvd_left _ _
    have hdb : d ∣ b := Nat.gcd_dvd_right _ _
    fin_cases i
    · exact hda.trans (Nat.gcd_dvd_left _ _)
    · exact hda.trans (Nat.gcd_dvd_right _ _)
    · exact hdb.trans (Nat.gcd_dvd_left _ _)
    · exact hdb.trans (Nat.gcd_dvd_right _ _)
  have hu (i : Fin 4) : d * u i = v i := Nat.mul_div_cancel' (hdiv i)
  refine ⟨d, u, c, hd, ?_, ?_, hu, ?_⟩
  · intro i
    by_contra! h
    have hz : u i = 0 := by omega
    have hu' := hu i
    rw [hz, Nat.mul_zero] at hu'
    exact (ne_of_gt (hpos i)) hu'.symm
  · intro i j hij
    exact hinj ((hu i).symm.trans (hij ▸ hu j))
  · have hbez_d := Nat.gcd_eq_gcd_ab a b
    have hbez_a := Nat.gcd_eq_gcd_ab (v 0) (v 1)
    have hbez_b := Nat.gcd_eq_gcd_ab (v 2) (v 3)
    change (a : ℤ) = _ at hbez_a
    change (b : ℤ) = _ at hbez_b
    have hbez : (d : ℤ) = ∑ i, c i * (v i : ℤ) := by
      rw [Fin.sum_univ_four]
      change (d : ℤ) = _ at hbez_d
      rw [hbez_d, hbez_a, hbez_b]
      simp [c]
      ring
    have heq : (d : ℤ) * (∑ i, c i * (u i : ℤ)) = (d : ℤ) * 1 := calc
      _ = ∑ i, c i * (v i : ℤ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hi : (d : ℤ) * (u i : ℤ) = (v i : ℤ) := by exact_mod_cast hu i
        rw [← hi]
        ring
      _ = _ := by simpa using hbez.symm
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact mul_left_cancel₀ hd' heq

theorem centered_reindex {n : ℕ} {v : Fin n → ℕ} {r : ℝ}
    (e : Fin n ≃ Fin n) (h : Centered (v ∘ e) r) : Centered v r := by
  intro s
  obtain ⟨t, z, hz⟩ := h (s ∘ e)
  exact ⟨t, z ∘ e.symm, fun i => by simpa [Function.comp_def] using hz (e.symm i)⟩

/-- Large primitive speed vectors can be treated by transverse integer directions. -/
theorem centered_large_primitive_of_plane_coverage
    (hplane : ∀ (v : Fin 4 → ℕ) (w : Fin 4 → ℤ), (∀ i, 0 < v i) → Function.Injective v →
      (¬ ∃ τ : ℝ, ∀ i, (w i : ℝ) = τ * (v i : ℝ)) → CenteredPlane v w (1 / 4))
    (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (c : Fin 4 → ℤ) (hbez : (∑ i, c i * (v i : ℤ)) = 1)
    (j : Fin 4) (hj : 1000 < v j) : Centered v (3 / 10) := by
  let e := Equiv.swap (Fin.last 3) j
  let q := v ∘ e
  have hq_large : 10 ^ 3 < q (Fin.last 3) := by
    simpa [q, e, Function.comp_def, Equiv.swap_apply_left] using hj
  obtain ⟨τ, w, hτ, hτ', hlast, hw⟩ :=
    exists_approximate_period (by decide : 0 < 10) q hq_large
  have htrans : ¬ ∃ a : ℝ, ∀ i, (w i : ℝ) = a * (q i : ℝ) := by
    rintro ⟨a, ha⟩
    have hq_pos : (0 : ℝ) < (q (Fin.last 3) : ℝ) := by exact_mod_cast hpos (e (Fin.last 3))
    have ht : a = τ := mul_right_cancel₀ hq_pos.ne' ((ha _).symm.trans hlast)
    have hsum : (∑ i, c (e i) * (q i : ℤ)) = 1 :=
      (Equiv.sum_comp e fun i => c i * (v i : ℤ)).trans hbez
    have hsum' : (∑ i, (c (e i) : ℝ) * (q i : ℝ)) = 1 := by exact_mod_cast hsum
    let z : ℤ := ∑ i, c (e i) * w i
    have hz : (z : ℝ) = τ := calc
      _ = ∑ i, (c (e i) : ℝ) * (w i : ℝ) := by dsimp only [z]; push_cast; rfl
      _ = τ * ∑ i, (c (e i) : ℝ) * (q i : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [ha i, ht]
        ring
      _ = τ := by rw [hsum', mul_one]
    have hz_pos : 0 < z := by exact_mod_cast (show (0 : ℝ) < (z : ℝ) by rwa [hz])
    have hz_lt : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by rwa [hz])
    omega
  have hp := hplane q w (fun i => hpos (e i)) (hinj.comp e.injective) htrans
  have hq := centered_of_approximate_period hp hw
  norm_num at hq
  exact centered_reindex e hq

/-- Above the explicit speed bound, one transverse integer direction suffices.
The assumptions identify the two coverage statements that would finish the proof. -/
theorem shifted_four_of_bounded_and_plane_coverage
    (hbounded : ∀ v : Fin 4 → ℕ, (∀ i, 0 < v i) → Function.Injective v →
      (∀ i, v i ≤ 1000) → Centered v (3 / 10))
    (hplane : ∀ (v : Fin 4 → ℕ) (w : Fin 4 → ℤ), (∀ i, 0 < v i) → Function.Injective v →
      (¬ ∃ τ : ℝ, ∀ i, (w i : ℝ) = τ * (v i : ℝ)) → CenteredPlane v w (1 / 4))
    (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  obtain ⟨d, u, c, hd, hu_pos, hu_inj, hdu, hbez⟩ := normalize_four v hpos hinj
  have hcovered : Centered u (3 / 10) := by
    by_cases hsmall : ∀ i, u i ≤ 1000
    · exact hbounded u hu_pos hu_inj hsmall
    push Not at hsmall
    obtain ⟨j, hj⟩ := hsmall
    exact centered_large_primitive_of_plane_coverage hplane u hu_pos hu_inj c hbez j hj
  have hcentered : Centered v (3 / 10) := by
    intro p
    obtain ⟨t, z, hz⟩ := hcovered p
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    refine ⟨t / (d : ℝ), z, fun i => ?_⟩
    have heq : (d : ℝ) * (u i : ℝ) = (v i : ℝ) := by exact_mod_cast hdu i
    rw [← heq, ← mul_assoc, div_mul_cancel₀ _ hd']
    exact hz i
  have h := centered_implies_shifted hcentered s
  norm_num at h
  exact h

end Research
