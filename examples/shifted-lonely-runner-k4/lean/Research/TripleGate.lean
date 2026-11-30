import Research.GateBoxes

namespace Research

/-- The three-coordinate counterpart of cyclic coverage. -/
def CyclicCoverageThree (p : ℕ) (v : Fin 3 → ZMod p) : Prop :=
  ∀ z : Fin 3 → ZMod p, ∃ k : ZMod p, ∀ i, badLength p ≤ (k * v i + z i).val

private abbrev goodTripleTime (p a lo hi t : ℕ) : Prop :=
  t < p ∧ badLength p ≤ t ∧ goodAtBox p a t lo hi

private def checkTripleTree (p a b lo hi : ℕ) : CyclicGateTree → Bool
  | .times x y z => decide (goodTripleTime p a lo hi x ∧ goodTripleTime p a lo hi y ∧
      goodTripleTime p a lo hi z ∧ spreadTimes p b x y z)
  | .split left right =>
    let m := (lo + hi) / 2
    checkTripleTree p a b lo m left && checkTripleTree p a b (m + 1) hi right

private theorem checkTripleTree_sound {p : ℕ} (hp : 0 < p) (a b z₁ z₂ : ℕ) (hz₂ : z₂ < p)
    (tree : CyclicGateTree) (lo hi : ℕ) (hlo : lo ≤ z₁) (hhi : z₁ ≤ hi)
    (hc : checkTripleTree p a b lo hi tree = true) :
    ∃ k, k < p ∧ badLength p ≤ k ∧ badLength p ≤ (k * a + z₁) % p ∧
      badLength p ≤ (k * b + z₂) % p := by
  induction tree generalizing lo hi with
  | times x y z =>
    have h := of_decide_eq_true hc
    have hs := h.2.2.2
    have hr := one_of_three_cyclic hs.1 hs.2.1 (Nat.mod_lt (z * b) hp) hz₂
      hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    simp only [Nat.mod_add_mod] at hr
    have result (t : ℕ) (ht : goodTripleTime p a lo hi t)
        (hgood : badLength p ≤ (t * b + z₂) % p) :
        ∃ k, k < p ∧ badLength p ≤ k ∧ badLength p ≤ (k * a + z₁) % p ∧
          badLength p ≤ (k * b + z₂) % p :=
      ⟨t, ht.1, ht.2.1, goodAtBox_sound ht.2.2 hlo hhi, hgood⟩
    rcases hr with h₁ | h₂ | h₃
    · exact result x h.1 h₁
    · exact result y h.2.1 h₂
    · exact result z h.2.2.1 h₃
  | split l r ihl ihr =>
    simp only [checkTripleTree, Bool.and_eq_true] at hc
    by_cases h : z₁ ≤ (lo + hi) / 2
    · exact ihl lo _ hlo h hc.1
    · exact ihr _ hi (by omega) hhi hc.2

/-- Check one normalized three-coordinate class using a packed phase partition. -/
def packedTripleCheck (p a b data : ℕ) : Bool :=
  match decodeCyclicTree p 100 data with
  | some (tree, 0) => checkTripleTree p a b 0 (p - 1) tree
  | _ => false

/-- The packed check proves coverage for the normalized speed residues `[1,a,b]`. -/
theorem cyclicThree_of_packed {p : ℕ} [NeZero p] (a b data : ℕ)
    (hc : packedTripleCheck p a b data = true) :
    CyclicCoverageThree p ![(1 : ZMod p), (a : ZMod p), (b : ZMod p)] := by
  obtain ⟨tree, ht, htree⟩ : ∃ tree, decodeCyclicTree p 100 data = some (tree, 0) ∧
      checkTripleTree p a b 0 (p - 1) tree = true := by
    unfold packedTripleCheck at hc
    split at hc
    · rename_i tree h
      exact ⟨tree, h, hc⟩
    · contradiction
  let v : Fin 3 → ZMod p := ![1, (a : ZMod p), (b : ZMod p)]
  change CyclicCoverageThree p v
  intro z
  let z' (i : Fin 3) : ZMod p := z i - z 0 * v i
  have hz₀ : z' 0 = 0 := by simp [z', v]
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have hz₁ : (z' 1).val ≤ p - 1 := by have := ZMod.val_lt (z' 1); omega
  obtain ⟨k, hk, h0, h1, h2⟩ := checkTripleTree_sound hp a b (z' 1).val (z' 2).val
    (ZMod.val_lt _) tree 0 (p - 1) (Nat.zero_le _) hz₁ htree
  have hz' (i : Fin 3) : badLength p ≤ ((k : ZMod p) * v i + z' i).val := by
    fin_cases i
    · simpa [v, hz₀, ZMod.val_cast_of_lt hk] using h0
    · simpa [v, ZMod.val_add, ZMod.val_mul, ZMod.val_cast_of_lt hk, ZMod.val_natCast,
        Nat.mul_mod_mod, Nat.mod_add_mod] using h1
    · simpa [v, ZMod.val_add, ZMod.val_mul, ZMod.val_cast_of_lt hk, ZMod.val_natCast,
        Nat.mul_mod_mod, Nat.mod_add_mod] using h2
  refine ⟨(k : ZMod p) - z 0, fun i => ?_⟩
  have heq : ((k : ZMod p) - z 0) * v i + z i = (k : ZMod p) * v i + z' i := by
    dsimp only [z']
    ring
  rw [heq]
  exact hz' i

/-- Verify a shard of the normalized three-coordinate table. -/
def packedTripleCheckShard (p : ℕ) (data : List (ℕ × ℕ)) : Bool :=
  data.all (fun entry => packedTripleCheck p (entry.1 / p) (entry.1 % p) entry.2)

theorem cyclicThree_of_packedShard {p : ℕ} [NeZero p] {keys : List (ℕ × ℕ)} {key data : ℕ}
    (h : packedTripleCheckShard p keys = true) (hm : (key, data) ∈ keys) :
    CyclicCoverageThree p ![(1 : ZMod p), (key / p : ℕ), (key % p : ℕ)] :=
  cyclicThree_of_packed _ _ _ (List.all_eq_true.mp h _ hm)

theorem CyclicCoverageThree.of_unit_mul {p : ℕ} {v : Fin 3 → ZMod p}
    (u : Units (ZMod p)) (h : CyclicCoverageThree p (fun i => (u : ZMod p) * v i)) :
    CyclicCoverageThree p v := by
  intro z
  obtain ⟨k, hk⟩ := h z
  exact ⟨k * (u : ZMod p), fun i => by simpa only [mul_assoc] using hk i⟩

theorem CyclicCoverageThree.of_reindex {p : ℕ} {v : Fin 3 → ZMod p}
    (e : Fin 3 ≃ Fin 3) (h : CyclicCoverageThree p (v ∘ e)) : CyclicCoverageThree p v := by
  intro z
  obtain ⟨k, hk⟩ := h (z ∘ e)
  exact ⟨k, fun i => by simpa [Function.comp_def] using hk (e.symm i)⟩

theorem CyclicCoverageThree.of_signs {p : ℕ} [NeZero p] {v : Fin 3 → ZMod p}
    (neg : Fin 3 → Bool)
    (h : CyclicCoverageThree p (fun i => if neg i then -v i else v i)) :
    CyclicCoverageThree p v := by
  intro z
  let r : ZMod p := ((badLength p - 1 : ℕ) : ZMod p)
  let z' (i : Fin 3) : ZMod p := if neg i then r - z i else z i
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

end Research
