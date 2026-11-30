import Research.BoundedReduction
import Research.CollisionClassify
import Research.DoubleZeroPeriod
import Research.GatePrime107
import Research.GateSpecial
import Research.SmallSignedOrbit
import Research.TightCases
import Research.TripleClassify

namespace Research

private def KnownFourException (w : Fin 4 → ZMod 107) : Prop :=
  ∃ t ∈ fourGateTemplates, w = fun i => (t i : ZMod 107)

private theorem fourTemplate_bound (v : Fin 4 → ℕ) (hv : v ∈ fourGateTemplates) :
    ∀ i, v i ≤ 7 := by
  simp [fourGateTemplates] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;> decide

private theorem fourTemplate_shifted (v : Fin 4 → ℕ) (hv : v ∈ fourGateTemplates)
    (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  simp [fourGateTemplates] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact shifted_1234 s
  · exact shifted_1346 s
  · exact shifted_1347 s
  · exact shifted_2357 s

/-- The modulus-107 certificate and approximate periods prove the primitive-speed case. -/
theorem shifted_primitive_of_mod107
    (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (hpr : ((v 0).gcd (v 1)).gcd ((v 2).gcd (v 3)) = 1) (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)| := by
  let _ : Fact (Nat.Prime 107) := ⟨by decide⟩
  have hFour (u : Fin 4 → ZMod 107) (hp : ∀ i, u i ≠ 0)
      (hd : ∀ i j, i ≠ j → ¬ SameSignedResidue (u i) (u j)) :
      CyclicCoverage 107 u ∨ ∃ w, KnownFourException w ∧ SignedResidueOrbit 107 u w := by
    rcases fourGate107 u hp hd with h | ⟨w, hm, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨w, hm, rfl⟩, h⟩
  rcases classify_cyclic_failure 107 (by decide) KnownFourException hFour
      cyclicTriple107_classify v hpos hinj s with h | h
  · exact h
  rcases h with hdouble | ⟨base, ⟨w, hw, rfl⟩, hsmall⟩ | ⟨r, hr, hsmall | hsmall⟩
  · exact shifted_of_two_zero_residues 107 (by decide) v hpos hinj hpr hdouble s
  · rcases shifted_or_scaled_of_small_signed_orbit 107 (by decide) v w hpos hinj hpr (fourTemplate_bound w hw) hsmall with ⟨d, e, _, he⟩ | hh
    · exact shifted_of_scaled_template v w d e he (fourTemplate_shifted w hw) s
    · exact hh s
  · let w : Fin 4 → ℕ := ![1, 1, r, 0]
    have hr' : r ≤ 7 := by rcases hr with rfl | rfl | rfl <;> decide
    have hw (i : Fin 4) : w i ≤ 7 := by fin_cases i <;> simp [w, hr']
    have hcast : (fun i => (w i : ZMod 107)) = ![1, 1, (r : ZMod 107), 0] := by
      funext i
      fin_cases i <;> simp [w]
    rw [← hcast] at hsmall
    rcases shifted_or_scaled_of_small_signed_orbit 107 (by decide) v w hpos hinj hpr hw hsmall with ⟨d, e, hd, he⟩ | hh
    · have hz : d * v (e 3) = 0 := by simpa [w] using he 3
      exact ((Nat.mul_pos hd (hpos (e 3))).ne' hz).elim
    · exact hh s
  · let w : Fin 4 → ℕ := ![1, 1, 1, r]
    have hr' : r ≤ 7 := by rcases hr with rfl | rfl | rfl <;> decide
    have hw (i : Fin 4) : w i ≤ 7 := by fin_cases i <;> simp [w, hr']
    have hcast : (fun i => (w i : ZMod 107)) = ![1, 1, 1, (r : ZMod 107)] := by
      funext i
      fin_cases i <;> simp [w]
    rw [← hcast] at hsmall
    rcases shifted_or_scaled_of_small_signed_orbit 107 (by decide) v w hpos hinj hpr hw hsmall with ⟨d, e, hd, he⟩ | hh
    · have heq : d * v (e 0) = d * v (e 1) := by
        calc
          _ = 1 := by simpa [w] using he 0
          _ = _ := by simpa [w] using (he 1).symm
      have hh := e.injective (hinj (Nat.eq_of_mul_eq_mul_left hd heq))
      exact ((by decide : (0 : Fin 4) ≠ 1) hh).elim
    · exact hh s

end Research
