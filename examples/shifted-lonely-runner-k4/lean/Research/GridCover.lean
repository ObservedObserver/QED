import Research.PhaseGrid

namespace Research

/-- A certificate partitions a grid box at integer cuts and assigns one time to each leaf. -/
inductive PhaseCover where
  | time (t : ℕ)
  | split (i : Fin 4) (cut : ℕ) (left right : PhaseCover)

private def checkCover (a lo hi : Fin 4 → ℕ) : PhaseCover → Bool
  | .time t => (List.finRange 4).all fun i =>
      let z := (t + lo i) / (25 * a i)
      decide (25 * a i * z + 5 * a i ≤ t + lo i ∧
        t + hi i ≤ 25 * a i * z + 20 * a i)
  | .split i cut left right =>
      checkCover a lo (Function.update hi i cut) left &&
        checkCover a (Function.update lo i (cut + 1)) hi right

private theorem checkCover_sound (a p : Fin 4 → ℕ) (cert : PhaseCover)
    (lo hi : Fin 4 → ℕ) (hp : ∀ i, lo i ≤ p i ∧ p i ≤ hi i)
    (hc : checkCover a lo hi cert = true) :
    ∃ t : ℕ, ∃ z : Fin 4 → ℕ, ∀ i,
      25 * a i * z i + 5 * a i ≤ t + p i ∧ t + p i ≤ 25 * a i * z i + 20 * a i := by
  induction cert generalizing lo hi with
  | time t =>
    refine ⟨t, fun i => (t + lo i) / (25 * a i), fun i => ?_⟩
    dsimp only
    unfold checkCover at hc
    have h := of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i))
    exact ⟨h.1.trans (Nat.add_le_add_left (hp i).1 _),
      (Nat.add_le_add_left (hp i).2 _).trans h.2⟩
  | split j cut left right ihleft ihright =>
    simp only [checkCover, Bool.and_eq_true] at hc
    by_cases h : p j ≤ cut
    · refine ihleft lo (Function.update hi j cut) (fun i => ⟨(hp i).1, ?_⟩) hc.1
      rcases eq_or_ne i j with rfl | hij
      · rwa [Function.update_self]
      · simpa only [Function.update_of_ne hij] using (hp i).2
    · refine ihright (Function.update lo j (cut + 1)) hi (fun i => ⟨?_, (hp i).2⟩) hc.2
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
        omega
      · simpa only [Function.update_of_ne hij] using (hp i).1

private def gridTop (a : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then 0 else 25 * a i - 1

/-- Check a certificate on the full finite phase grid with the first phase set to zero. -/
def PhaseCover.check (a : Fin 4 → ℕ) (cert : PhaseCover) : Bool :=
  checkCover a (fun _ => 0) (gridTop a) cert

/-- Soundness of the grid certificate for the real-time, arbitrary-shift runner problem. -/
theorem shifted_of_checked_cover (v a : Fin 4 → ℕ) (C : ℕ)
    (hC : 0 < C) (ha : ∀ i, 0 < a i) (hprod : ∀ i, 5 * a i * v i = C)
    (cert : PhaseCover) (hc : cert.check a = true) (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  let P (i : Fin 4) : ℕ := 5 * a i
  have hP (i : Fin 4) : 0 < P i := Nat.mul_pos (by decide) (ha i)
  have hgrid (p : (i : Fin 4) → Fin ((4 + 1) * P i)) (hp : (p 0).val = 0) :
      ∃ (T : ℝ) (z : Fin 4 → ℤ), ∀ i,
        ((P i : ℤ) * z i + (a i : ℤ) : ℤ) ≤ T + ((p i).val : ℝ) / ((4 : ℝ) + 1) ∧
        T + ((p i).val : ℝ) / ((4 : ℝ) + 1) ≤ ((P i : ℤ) * z i + 4 * (a i : ℤ) : ℤ) := by
    have hbox (i : Fin 4) : 0 ≤ (p i).val ∧ (p i).val ≤ gridTop a i := by
      refine ⟨Nat.zero_le _, ?_⟩
      by_cases hi : i = 0
      · subst i
        simp [gridTop, hp]
      · simp only [gridTop, hi, ite_false]
        have hlt : (p i).val < 25 * a i := calc
          _ < (4 + 1) * P i := (p i).isLt
          _ = 25 * a i := by simp [P, ← Nat.mul_assoc]
        omega
    obtain ⟨t, z, hz⟩ := checkCover_sound a (fun i => (p i).val) cert _ _ hbox hc
    refine ⟨(t : ℝ) / 5, fun i => (z i : ℤ), fun i => ?_⟩
    have hleft :
        (25 : ℝ) * (a i : ℝ) * (z i : ℝ) + 5 * (a i : ℝ) ≤ (t : ℝ) + (p i).val := by
      exact_mod_cast (hz i).1
    have hright :
        (t : ℝ) + (p i).val ≤ (25 : ℝ) * (a i : ℝ) * (z i : ℝ) + 20 * (a i : ℝ) := by
      exact_mod_cast (hz i).2
    dsimp only [P]
    push_cast
    constructor <;> linarith
  obtain ⟨T, z, hz⟩ := intervals_of_phase_grid 0 P hP
    (fun i => (a i : ℤ)) (fun i => 4 * (a i : ℤ)) hgrid (fun i => (P i : ℝ) * s i)
  refine ⟨T / (C : ℝ), fun i m => ?_⟩
  have hden : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hscale : (P i : ℝ) * (v i : ℝ) = (C : ℝ) := by
    dsimp only [P]
    exact_mod_cast hprod i
  have heq : (P i : ℝ) * (T / (C : ℝ) * (v i : ℝ) + s i) = T + (P i : ℝ) * s i := by
    rw [mul_add, mul_left_comm, hscale, div_mul_cancel₀ _ hden.ne']
  have haR : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast ha i
  have hleft := (hz i).1
  have hright := (hz i).2
  rw [← heq] at hleft hright
  dsimp only [P] at hleft hright
  push_cast at hleft hright
  have hlo : (1 / 5 : ℝ) ≤ T / (C : ℝ) * (v i : ℝ) + s i - (z i : ℝ) := by
    apply le_of_mul_le_mul_left _ haR
    linarith
  have hhi : T / (C : ℝ) * (v i : ℝ) + s i - (z i : ℝ) ≤ (4 / 5 : ℝ) := by
    apply le_of_mul_le_mul_left _ haR
    linarith
  rcases le_or_gt m (z i) with hm | hm
  · have hcast : (m : ℝ) ≤ (z i : ℝ) := by exact_mod_cast hm
    rw [abs_of_nonneg] <;> linarith
  · have hm' : z i + 1 ≤ m := by omega
    have hcast : (z i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm'
    rw [abs_of_nonpos] <;> linarith

end Research
