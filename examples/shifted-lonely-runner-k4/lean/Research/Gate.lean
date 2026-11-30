import Mathlib.Tactic

namespace Research

/-- On a grid of denominator `p`, at most this many consecutive residues
can lie in an open arc of length `2/5`. -/
def badLength (p : ℕ) : ℕ := (2 * p + 4) / 5

/-- Every choice of four cyclic phase offsets has a grid time at which all
four residues lie outside the forbidden cyclic interval. -/
def CyclicCoverage (p : ℕ) (v : Fin 4 → ZMod p) : Prop :=
  ∀ z : Fin 4 → ZMod p, ∃ k : ZMod p, ∀ i, badLength p ≤ (k * v i + z i).val

private theorem le_five_badLength (p : ℕ) : 2 * p ≤ 5 * badLength p := by
  unfold badLength
  omega

/-- A cyclic coverage certificate gives a real lonely-runner witness for
arbitrary starting positions, with some time in the certified cyclic grid. -/
theorem shifted_of_cyclic_coverage (p : ℕ) [NeZero p] (v : Fin 4 → ℕ)
    (h : CyclicCoverage p (fun i => (v i : ZMod p))) (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  let x (i : Fin 4) : ℝ := (p : ℝ) * (s i + 1 / 5)
  obtain ⟨k, hk⟩ := h (fun i => (⌊x i⌋ : ZMod p))
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  let t : ℝ := (k.val : ℝ) / (p : ℝ)
  refine ⟨t, fun i m => ?_⟩
  let y : ℤ := (k.val : ℤ) * (v i : ℤ) + ⌊x i⌋
  let z : ℤ := y / (p : ℤ)
  let r : ℤ := y % (p : ℤ)
  have hy : (y : ZMod p) = k * (v i : ZMod p) + (⌊x i⌋ : ZMod p) := by
    simp [y]
  have hr : ((k * (v i : ZMod p) + (⌊x i⌋ : ZMod p)).val : ℤ) = r := by
    rw [← hy, ZMod.val_intCast]
  have hbound : 2 * p ≤ 5 * (k * (v i : ZMod p) + (⌊x i⌋ : ZMod p)).val :=
    (le_five_badLength p).trans (Nat.mul_le_mul_left 5 (hk i))
  have hlow : (2 : ℤ) * p ≤ 5 * r := by
    rw [← hr]
    exact_mod_cast hbound
  have hhigh : r + 1 ≤ (p : ℤ) := by
    have hlt := Int.emod_lt_of_pos y hpZ
    change r < (p : ℤ) at hlt
    omega
  have hdecomp : (y : ℝ) = (p : ℝ) * (z : ℝ) + (r : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod y (p : ℤ)).symm
  have hyR : (y : ℝ) = (k.val : ℝ) * (v i : ℝ) + (⌊x i⌋ : ℝ) := by
    simp [y]
  have htime : (p : ℝ) * t = k.val := by
    dsimp [t]
    field_simp
  have hscaled : (p : ℝ) * (t * (v i : ℝ) + s i - (z : ℝ) + 1 / 5) =
      (r : ℝ) + (x i - (⌊x i⌋ : ℝ)) := by
    calc
      _ = (p : ℝ) * t * (v i : ℝ) + x i - (p : ℝ) * (z : ℝ) := by dsimp [x]; ring
      _ = _ := by rw [htime]; linarith
  have hleft : (1 / 5 : ℝ) ≤ t * (v i : ℝ) + s i - (z : ℝ) := by
    apply (le_of_mul_le_mul_left · hpR)
    have hrR : (2 : ℝ) * p ≤ 5 * (r : ℝ) := by exact_mod_cast hlow
    linarith [Int.floor_le (x i)]
  have hright : t * (v i : ℝ) + s i - (z : ℝ) ≤ (4 / 5 : ℝ) := by
    apply (le_of_mul_le_mul_left · hpR)
    have hrR : (r : ℝ) + 1 ≤ p := by exact_mod_cast hhigh
    linarith [Int.lt_floor_add_one (x i)]
  rcases le_or_gt m z with hm | hm
  · have hmR : (m : ℝ) ≤ z := by exact_mod_cast hm
    rw [abs_of_nonneg] <;> linarith
  · have hz : z + 1 ≤ m := by omega
    have hzR : (z : ℝ) + 1 ≤ m := by exact_mod_cast hz
    rw [abs_of_nonpos] <;> linarith

/-- A translation of the cyclic time absorbs the first phase whenever the
first speed is a unit. -/
theorem cyclicCoverage_of_zero_phase {p : ℕ} {v : Fin 4 → ZMod p}
    (u : Units (ZMod p)) (hu : (u : ZMod p) = v 0)
    (h : ∀ z : Fin 4 → ZMod p, z 0 = 0 →
      ∃ k : ZMod p, ∀ i, badLength p ≤ (k * v i + z i).val) :
    CyclicCoverage p v := by
  intro z
  let t : ZMod p := -z 0 * ((u⁻¹ : Units (ZMod p)) : ZMod p)
  let z' (i : Fin 4) : ZMod p := t * v i + z i
  have hz' : z' 0 = 0 := by
    dsimp [z', t]
    rw [← hu, mul_assoc, Units.inv_mul, mul_one, neg_add_cancel]
  obtain ⟨k, hk⟩ := h z' hz'
  refine ⟨k + t, fun i => ?_⟩
  simpa only [add_mul, add_assoc, z'] using hk i

/-- Multiplying the speed residues by a common unit permutes the sample times. -/
theorem CyclicCoverage.of_unit_mul {p : ℕ} {v : Fin 4 → ZMod p}
    (u : Units (ZMod p)) (h : CyclicCoverage p (fun i => (u : ZMod p) * v i)) :
    CyclicCoverage p v := by
  intro z
  obtain ⟨k, hk⟩ := h z
  exact ⟨k * (u : ZMod p), fun i => by simpa only [mul_assoc] using hk i⟩

/-- A permutation of the speeds corresponds to a permutation of the phases. -/
theorem CyclicCoverage.of_reindex {p : ℕ} {v : Fin 4 → ZMod p}
    (e : Fin 4 ≃ Fin 4) (h : CyclicCoverage p (v ∘ e)) : CyclicCoverage p v := by
  intro z
  obtain ⟨k, hk⟩ := h (z ∘ e)
  exact ⟨k, fun i => by simpa [Function.comp_def] using hk (e.symm i)⟩


theorem badLength_pos {p : ℕ} (hp : 0 < p) : 0 < badLength p := by
  unfold badLength
  omega

theorem badLength_le (p : ℕ) : badLength p ≤ p := by
  unfold badLength
  omega

theorem val_reflect_good {p b : ℕ} [NeZero p] (hb : 0 < b) (hbp : b ≤ p)
    (x : ZMod p) : b ≤ (((b - 1 : ℕ) : ZMod p) - x).val ↔ b ≤ x.val := by
  have hxp : x.val < p := ZMod.val_lt x
  let r : ℤ := (b : ℤ) - 1 - (x.val : ℤ)
  have hr : (r : ZMod p) = ((b - 1 : ℕ) : ZMod p) - x := by
    dsimp [r]
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_one,
      Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_zmod_val]
  have hv : ((r : ZMod p).val : ℤ) = r % (p : ℤ) := ZMod.val_intCast r
  rw [← hr]
  by_cases h : b ≤ x.val
  · simp only [h, iff_true]
    have hmod : r % (p : ℤ) = r + p := by
      have hlt : r + p < (p : ℤ) := by omega
      have hnonneg : 0 ≤ r + (p : ℤ) := by omega
      calc
        r % (p : ℤ) = ((r + (p : ℤ)) % (p : ℤ)) := by rw [Int.add_emod_right]
        _ = _ := Int.emod_eq_of_lt hnonneg hlt
    rw [hmod] at hv
    omega
  · simp only [h, iff_false, not_le]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hv
    omega

/-- Independent reversals of the direction only reflect the cyclic forbidden
interval and translate its phase. -/
theorem CyclicCoverage.of_signs {p : ℕ} [NeZero p] {v : Fin 4 → ZMod p}
    (neg : Fin 4 → Bool)
    (h : CyclicCoverage p (fun i => if neg i then -v i else v i)) :
    CyclicCoverage p v := by
  intro z
  let b := badLength p
  let r : ZMod p := ((b - 1 : ℕ) : ZMod p)
  let z' (i : Fin 4) : ZMod p := if neg i then r - z i else z i
  obtain ⟨k, hk⟩ := h z'
  refine ⟨k, fun i => ?_⟩
  have hi := hk i
  cases hn : neg i
  · simpa [z', hn] using hi
  · simp [z', hn] at hi
    have heq : -(k * v i) + (r - z i) = r - (k * v i + z i) := by ring
    rw [heq] at hi
    exact (val_reflect_good (badLength_pos (Nat.pos_of_ne_zero (NeZero.ne p)))
      (badLength_le p) _).mp hi

private def goodMask (p v z : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => goodMask p v z q |||
      (if badLength p ≤ (q * v + z) % p then 2 ^ q else 0)

private theorem testBit_goodMask (p v z q k : ℕ) :
    (goodMask p v z q).testBit k =
      (decide (k < q) && decide (badLength p ≤ (k * v + z) % p)) := by
  induction q with
  | zero => simp [goodMask]
  | succ q ih =>
    simp only [goodMask, Nat.testBit_or, ih]
    by_cases heq : q = k
    · subst k
      by_cases h : badLength p ≤ (q * v + z) % p <;> simp [h]
    · have hlt : k < q + 1 ↔ k < q := by omega
      by_cases h : badLength p ≤ (q * v + z) % p <;> simp [h, heq, hlt]

/-- Check every triple of phase offsets after normalizing the first to zero. -/
def cyclicGateCheck (p : ℕ) (v : Fin 4 → ℕ) : Bool :=
  let first := goodMask p (v 0) 0 p
  let masks (i : Fin 4) := (List.range p).map fun z => goodMask p (v i) z p
  let second := masks 1
  let third := masks 2
  let fourth := masks 3
  second.all fun b =>
    let ab := first &&& b
    third.all fun c =>
      let abc := ab &&& c
      fourth.all fun d => abc &&& d != 0

private theorem exists_testBit_of_ne_zero {n : ℕ} (h : n ≠ 0) :
    ∃ k : ℕ, n.testBit k = true :=
  ⟨n.log2, Nat.testBit_log2 h⟩

-- Interpret a nonempty intersection of four good masks as a valid time.
theorem cyclicCoverage_of_gateCheck {p : ℕ} [NeZero p] (v : Fin 4 → ℕ)
    (u : Units (ZMod p)) (hu : (u : ZMod p) = (v 0 : ZMod p))
    (h : cyclicGateCheck p v = true) :
    CyclicCoverage p (fun i => (v i : ZMod p)) := by
  apply cyclicCoverage_of_zero_phase u hu
  intro z hz
  let m (i : Fin 4) := goodMask p (v i) (z i).val p
  have hzv (i : Fin 4) : (z i).val ∈ List.range p :=
    List.mem_range.mpr (ZMod.val_lt _)
  have hm (i : Fin 4) : m i ∈ (List.range p).map (fun a => goodMask p (v i) a p) :=
    List.mem_map.mpr ⟨(z i).val, hzv i, rfl⟩
  have h0 : m 0 = goodMask p (v 0) 0 p := by simp [m, hz]
  unfold cyclicGateCheck at h
  have hmasks := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h
    (m 1) (hm 1)) (m 2) (hm 2)) (m 3) (hm 3)
  change (goodMask p (v 0) 0 p &&& m 1 &&& m 2 &&& m 3 != 0) = true at hmasks
  rw [← h0] at hmasks
  obtain ⟨k, hk⟩ := exists_testBit_of_ne_zero (by simpa using hmasks)
  simp only [Nat.testBit_and, Bool.and_eq_true] at hk
  have hgood (i : Fin 4) : (m i).testBit k = true := by
    fin_cases i
    · exact hk.1.1.1
    · exact hk.1.1.2
    · exact hk.1.2
    · exact hk.2
  have hkt : k < p := by
    have hbit := hgood 0
    simp only [m, testBit_goodMask, Bool.and_eq_true, decide_eq_true_eq] at hbit
    exact hbit.1
  refine ⟨(k : ZMod p), fun i => ?_⟩
  have hbits := hgood i
  simp only [m, testBit_goodMask, Bool.and_eq_true, decide_eq_true_eq] at hbits
  rw [ZMod.val_add, ZMod.val_mul, ZMod.val_cast_of_lt hkt, ZMod.val_natCast]
  rw [Nat.mul_mod_mod, Nat.mod_add_mod]
  exact hbits.2

end Research
