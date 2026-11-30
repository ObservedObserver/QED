import Research.CollisionAbsorption
import Research.ResidueOrbit

namespace Research

private theorem SameSignedResidue.refl {p : ℕ} (a : ZMod p) : SameSignedResidue a a :=
  Or.inl rfl

private theorem SameSignedResidue.symm {p : ℕ} {a b : ZMod p} (h : SameSignedResidue a b) :
    SameSignedResidue b a := by
  rcases h with e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, neg_neg])

private theorem SameSignedResidue.trans {p : ℕ} {a b c : ZMod p}
    (h : SameSignedResidue a b) (k : SameSignedResidue b c) : SameSignedResidue a c := by
  rcases h with e | e <;> rcases k with f | f
  · exact Or.inl (e.trans f)
  · exact Or.inr (e.trans f)
  · exact Or.inr (by rw [e, f])
  · exact Or.inl (by rw [e, f, neg_neg])

private theorem SameSignedResidue.mul_right {p : ℕ} {a b : ZMod p}
    (h : SameSignedResidue a b) (c : ZMod p) : SameSignedResidue (a * c) (b * c) := by
  rcases h with e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by rw [e, neg_mul])

private theorem SameSignedResidue.cancel_left {p : ℕ} [Fact (Nat.Prime p)]
    {a b c : ZMod p} (ha : a ≠ 0) (h : SameSignedResidue (a * b) (a * c)) :
    SameSignedResidue b c := by
  rcases h with e | e
  · exact Or.inl (mul_left_cancel₀ ha e)
  · exact Or.inr (mul_left_cancel₀ ha (by rwa [mul_neg]))

/-- Residue patterns left after testing both types of cyclic coverage. -/
def CyclicFailurePattern (p : ℕ) (v : Fin 4 → ZMod p)
    (isFourException : (Fin 4 → ZMod p) → Prop) : Prop :=
  (∃ i j : Fin 4, i ≠ j ∧ v i = 0 ∧ v j = 0) ∨
  (∃ w : Fin 4 → ZMod p, isFourException w ∧ SignedResidueOrbit p v w) ∨
  ∃ r : ℕ, TripleExceptionalRatio r ∧
    (SignedResidueOrbit p v ![1, 1, (r : ZMod p), 0] ∨
      SignedResidueOrbit p v ![1, 1, 1, (r : ZMod p)])

private theorem ratio_of_signed_reciprocal {p r s : ℕ} (hp : 17 < p)
    (hr : TripleExceptionalRatio r) (hs : TripleExceptionalRatio s)
    (h : SameSignedResidue ((r : ZMod p) * (s : ZMod p)) 1) : r = 1 := by
  have hlim : r * s ≤ 16 := by
    rcases hr with h₁ | h₂ | h₄ <;> rcases hs with h₁' | h₂' | h₄' <;> simp_all
  have hpos : 0 < s := by rcases hs with h₁ | h₂ | h₄ <;> omega
  rcases h with he | he
  · have he' : ((r * s : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using he
    have hm := (ZMod.natCast_eq_natCast_iff (r * s) 1 p).mp he'
    change (r * s) % p = 1 % p at hm
    rw [Nat.mod_eq_of_lt (by omega : r * s < p), Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    exact Nat.dvd_one.mp ⟨s, hm.symm⟩
  · have he' : ((r * s + 1 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simp [he]
    have hm := (ZMod.natCast_eq_natCast_iff (r * s + 1) 0 p).mp he'
    change (r * s + 1) % p = 0 % p at hm
    rw [Nat.mod_eq_of_lt (by omega : r * s + 1 < p), Nat.zero_mod] at hm
    omega

private theorem extend_order (i : Fin 4) (e : Fin 3 ≃ Fin 3) :
    ∃ E : Fin 4 ≃ Fin 4, E 3 = i ∧ ∀ j : Fin 3, E j.castSucc = i.succAbove (e j) := by
  let f : Fin 4 → Fin 4 := Fin.lastCases i (fun j => i.succAbove (e j))
  have hfL : f (Fin.last 3) = i := Fin.lastCases_last
  have hfC (j : Fin 3) : f j.castSucc = i.succAbove (e j) := Fin.lastCases_castSucc j
  have hf : Function.Injective f := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [hfL, hfC] at hab
        exact (Fin.succAbove_ne i (e j) hab.symm).elim
    | cast k =>
      induction b using Fin.lastCases with
      | last =>
        rw [hfC, hfL] at hab
        exact (Fin.succAbove_ne i (e k) hab).elim
      | cast j =>
        rw [hfC, hfC] at hab
        rw [e.injective (Fin.succAbove_right_injective hab)]
  let E := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  exact ⟨E, rfl, hfC⟩

private theorem member_four (e : Fin 4 ≃ Fin 4) (i : Fin 4) :
    i = e 0 ∨ i = e 1 ∨ i = e 2 ∨ i = e 3 := by
  obtain ⟨j, rfl⟩ := e.surjective i
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem orbit_four_layout {p : ℕ} (v w : Fin 4 → ZMod p) (e : Fin 4 ≃ Fin 4)
    (a : ZMod p) (ha : a ≠ 0) (h0 : SameSignedResidue (v (e 0)) (a * w 0))
    (h1 : SameSignedResidue (v (e 1)) (a * w 1))
    (h2 : SameSignedResidue (v (e 2)) (a * w 2))
    (h3 : SameSignedResidue (v (e 3)) (a * w 3)) :
    SignedResidueOrbit p v w := by
  refine ⟨e, a, ha, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem expand_triple_orbit {p : ℕ} (v : Fin 4 → ZMod p) (i : Fin 4) (r : ℕ)
    (h : SignedResidueOrbit p (v ∘ i.succAbove) ![1, 1, (r : ZMod p)]) :
    ∃ e : Fin 4 ≃ Fin 4, e 3 = i ∧ ∃ a : ZMod p, a ≠ 0 ∧
      SameSignedResidue (v (e 0)) a ∧ SameSignedResidue (v (e 1)) a ∧
      SameSignedResidue (v (e 2)) (a * (r : ZMod p)) := by
  obtain ⟨e, a, ha, h⟩ := h
  obtain ⟨E, hE, hEc⟩ := extend_order i e
  refine ⟨E, hE, a, ha, ?_, ?_, ?_⟩
  · change SameSignedResidue (v (E (Fin.castSucc (0 : Fin 3)))) a
    rw [hEc]
    simpa using h 0
  · change SameSignedResidue (v (E (Fin.castSucc (1 : Fin 3)))) a
    rw [hEc]
    simpa using h 1
  · change SameSignedResidue (v (E (Fin.castSucc (2 : Fin 3)))) (a * (r : ZMod p))
    rw [hEc]
    simpa using h 2

private theorem signed_collision_witness {p : ℕ} [NeZero p] (v : Fin 4 → ℕ)
    (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v) (s : Fin 4 → ℝ)
    (i j : Fin 4) (hji : j ≠ i)
    (hmod : SameSignedResidue (v i : ZMod p) (v j : ZMod p))
    (hgate : CyclicCoverageExcept p (fun a => (v a : ZMod p)) i) :
    ∃ t : ℝ, ∀ a : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v a : ℝ) + s a - (m : ℝ)| := by
  rcases hmod with he | he
  · exact shifted_of_cyclic_except_signed p v hpos hinj i j hji 1 (Or.inl rfl)
      (by simpa using he) hgate s
  · exact shifted_of_cyclic_except_signed p v hpos hinj i j hji (-1) (Or.inr rfl)
      (by simpa using he) hgate s

private theorem orbit_of_triple_and_collision {p : ℕ} (v : Fin 4 → ZMod p)
    (e : Fin 4 ≃ Fin 4) (a : ZMod p) (ha : a ≠ 0) (r : ℕ)
    (h0 : SameSignedResidue (v (e 0)) a) (h1 : SameSignedResidue (v (e 1)) a)
    (h2 : SameSignedResidue (v (e 2)) (a * (r : ZMod p)))
    (h3 : SameSignedResidue (v (e 3)) a) :
    SignedResidueOrbit p v ![1, 1, 1, (r : ZMod p)] := by
  let E := (Equiv.swap (2 : Fin 4) 3).trans e
  have hE0 : E 0 = e 0 := by
    dsimp only [E, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3)]
  have hE1 : E 1 = e 1 := by
    dsimp only [E, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
  have hE2 : E 2 = e 3 := by simp [E]
  have hE3 : E 3 = e 2 := by simp [E]
  exact orbit_four_layout v _ E a ha (by simpa [hE0] using h0) (by simpa [hE1] using h1)
    (by simpa [hE2] using h3) (by simpa [hE3] using h2)

private theorem exclude_distinct_double_pairs {p : ℕ} [Fact (Nat.Prime p)] (hp : 17 < p)
    (v : Fin 4 → ZMod p) (e f : Fin 4 ≃ Fin 4) (hfe : f 3 = e 0)
    (a b : ZMod p) (ha : a ≠ 0) (r s : ℕ)
    (hr : TripleExceptionalRatio r) (hs : TripleExceptionalRatio s)
    (hsep : ¬ SameSignedResidue a (a * (r : ZMod p)))
    (he1 : SameSignedResidue (v (e 1)) a)
    (he2 : SameSignedResidue (v (e 2)) (a * (r : ZMod p)))
    (he3 : SameSignedResidue (v (e 3)) (a * (r : ZMod p)))
    (hf0 : SameSignedResidue (v (f 0)) b)
    (hf1 : SameSignedResidue (v (f 1)) b)
    (hf2 : SameSignedResidue (v (f 2)) (b * (s : ZMod p))) : False := by
  have hh (i : Fin 4) (h0 : i ≠ e 0) (h1 : i ≠ e 1) :
      SameSignedResidue (v i) (a * (r : ZMod p)) := by
    rcases member_four e i with h | h | h | h
    · exact (h0 h).elim
    · exact (h1 h).elim
    · exact h ▸ he2
    · exact h ▸ he3
  have hj0 : f 0 ≠ e 0 := by
    intro h
    exact (show (0 : Fin 4) ≠ 3 by decide) (f.injective (h.trans hfe.symm))
  have hj1 : f 1 ≠ e 0 := by
    intro h
    exact (show (1 : Fin 4) ≠ 3 by decide) (f.injective (h.trans hfe.symm))
  have hneq : f 0 ≠ f 1 := by
    intro h
    exact (show (0 : Fin 4) ≠ 1 by decide) (f.injective h)
  have hk01 : f 0 ≠ e 1 := by
    intro h
    have h1 : f 1 ≠ e 1 := fun h' => hneq (h.trans h'.symm)
    have hx : SameSignedResidue (v (f 0)) a := h ▸ he1
    exact hsep (hx.symm.trans (hf0.trans (hf1.symm.trans (hh _ hj1 h1))))
  have hk11 : f 1 ≠ e 1 := by
    intro h
    have h0 : f 0 ≠ e 1 := fun h' => hneq (h'.trans h.symm)
    have hx : SameSignedResidue (v (f 1)) a := h ▸ he1
    exact hsep (hx.symm.trans (hf1.trans (hf0.symm.trans (hh _ hj0 h0))))
  have hf2e : f 2 = e 1 := by
    rcases member_four f (e 1) with h | h | h | h
    · exact (hk01 h.symm).elim
    · exact (hk11 h.symm).elim
    · exact h.symm
    · exact ((show (1 : Fin 4) ≠ 0 by decide) (e.injective (h.trans hfe))).elim
  have hba : SameSignedResidue b (a * (r : ZMod p)) := hf0.symm.trans (hh _ hj0 hk01)
  have hab : SameSignedResidue a (b * (s : ZMod p)) := he1.symm.trans (hf2e ▸ hf2)
  have hmul : SameSignedResidue (a * 1) (a * ((r : ZMod p) * (s : ZMod p))) := by
    simpa [mul_assoc] using hab.trans (hba.mul_right (s : ZMod p))
  have hprod := (hmul.cancel_left ha).symm
  have hr1 := ratio_of_signed_reciprocal hp hr hs hprod
  apply hsep
  simpa [hr1] using SameSignedResidue.refl a

/-- Four-coordinate coverage and three-coordinate coverage leave only the named
residue patterns. Distinct double pairs cannot survive the two possible omissions. -/
theorem classify_cyclic_failure (p : ℕ) [Fact (Nat.Prime p)] [NeZero p] (hp : 17 < p)
    (isFourException : (Fin 4 → ZMod p) → Prop)
    (hfour : ∀ u : Fin 4 → ZMod p, (∀ i, u i ≠ 0) →
      (∀ i j, i ≠ j → ¬ SameSignedResidue (u i) (u j)) →
      CyclicCoverage p u ∨ ∃ w, isFourException w ∧ SignedResidueOrbit p u w)
    (hthree : ∀ u : Fin 3 → ZMod p, (∀ i, u i ≠ 0) →
      (∀ z : Fin 3 → ZMod p, ∃ k : ZMod p, ∀ j : Fin 3, badLength p ≤ (k * u j + z j).val) ∨
        ∃ r : ℕ, TripleExceptionalRatio r ∧ SignedResidueOrbit p u ![1, 1, (r : ZMod p)])
    (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v) (s : Fin 4 → ℝ) :
    (∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)|) ∨
      CyclicFailurePattern p (fun i => (v i : ZMod p)) isFourException := by
  let u (i : Fin 4) : ZMod p := v i
  by_cases hsol : ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)|
  · exact Or.inl hsol
  right
  have hbad (i : Fin 4) (hnz : ∀ j, j ≠ i → u j ≠ 0)
      (hfail : ¬ CyclicCoverageExcept p u i) :
      ∃ r : ℕ, TripleExceptionalRatio r ∧
        ∃ e : Fin 4 ≃ Fin 4, e 3 = i ∧ ∃ a : ZMod p, a ≠ 0 ∧
          SameSignedResidue (u (e 0)) a ∧ SameSignedResidue (u (e 1)) a ∧
          SameSignedResidue (u (e 2)) (a * (r : ZMod p)) := by
    rcases hthree (u ∘ i.succAbove) (fun j => hnz _ (Fin.succAbove_ne i j)) with h | ⟨r, hr, h⟩
    · exact (hfail (CyclicCoverageExcept.of_succAbove i h)).elim
    · exact ⟨r, hr, expand_triple_orbit u i r h⟩
  by_cases hd : ∃ i j : Fin 4, i ≠ j ∧ u i = 0 ∧ u j = 0
  · exact Or.inl hd
  right
  by_cases hz : ∃ i : Fin 4, u i = 0
  · obtain ⟨i, hi⟩ := hz
    have hnz (j : Fin 4) (hj : j ≠ i) : u j ≠ 0 := fun h => hd ⟨j, i, hj, h, hi⟩
    have hfail : ¬ CyclicCoverageExcept p u i := fun h =>
      hsol (shifted_of_cyclic_except_zero p v i (hpos i) hi h s)
    obtain ⟨r, hr, e, he, a, ha, h0, h1, h2⟩ := hbad i hnz hfail
    have h3 : SameSignedResidue (u (e 3)) (a * (0 : ZMod p)) := Or.inl (by simp [he, hi])
    exact Or.inr ⟨r, hr, Or.inl (orbit_four_layout u _ e a ha
      (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3))⟩
  have hnz (i : Fin 4) : u i ≠ 0 := fun h => hz ⟨i, h⟩
  by_cases hdup : ∃ i j : Fin 4, j ≠ i ∧ SameSignedResidue (u i) (u j)
  · obtain ⟨i, j, hji, hij⟩ := hdup
    have hfail : ¬ CyclicCoverageExcept p u i := fun h =>
      hsol (signed_collision_witness (p := p) v hpos hinj s i j hji hij h)
    obtain ⟨r, hr, e, he, a, ha, h0, h1, h2⟩ := hbad i (fun k _ => hnz k) hfail
    by_cases had : SameSignedResidue (u j) a
    · have h3 : SameSignedResidue (u (e 3)) a := he ▸ hij.trans had
      exact Or.inr ⟨r, hr, Or.inr (orbit_of_triple_and_collision u e a ha r h0 h1 h2 h3)⟩
    · have hj2 : j = e 2 := by
        rcases member_four e j with h | h | h | h
        · exact (had (h ▸ h0)).elim
        · exact (had (h ▸ h1)).elim
        · exact h
        · exact (hji (h.trans he)).elim
      have h3 : SameSignedResidue (u (e 3)) (a * (r : ZMod p)) := he ▸ hij.trans (hj2 ▸ h2)
      have hsep : ¬ SameSignedResidue a (a * (r : ZMod p)) := fun h =>
        had ((hj2 ▸ h2).trans h.symm)
      have hfail₂ : ¬ CyclicCoverageExcept p u (e 0) := fun h =>
        hsol (signed_collision_witness (p := p) v hpos hinj s (e 0) (e 1)
          (fun heq => (show (1 : Fin 4) ≠ 0 by decide) (e.injective heq)) (h0.trans h1.symm) h)
      obtain ⟨r₂, hr₂, f, hf, b, _, hf0, hf1, hf2⟩ :=
        hbad (e 0) (fun k _ => hnz k) hfail₂
      exact (exclude_distinct_double_pairs hp u e f hf a b ha r r₂ hr hr₂ hsep h1 h2 h3 hf0 hf1 hf2).elim
  · have hneq (i j : Fin 4) (hij : i ≠ j) : ¬ SameSignedResidue (u i) (u j) :=
      fun h => hdup ⟨i, j, hij.symm, h⟩
    rcases hfour u hnz hneq with h | h
    · exact (hsol (shifted_of_cyclic_coverage p v h s)).elim
    · exact Or.inl h

end Research
