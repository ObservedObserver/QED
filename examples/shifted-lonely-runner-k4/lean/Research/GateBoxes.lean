import Research.Gate

namespace Research

theorem one_of_three_cyclic {p a b c z : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c < p) (hz : z < p)
    (h₁ : b - a ≤ p - badLength p) (h₂ : c - b ≤ p - badLength p)
    (h₃ : p + a - c ≤ p - badLength p) :
    badLength p ≤ (a + z) % p ∨ badLength p ≤ (b + z) % p ∨
      badLength p ≤ (c + z) % p := by
  by_contra! h
  have hwrap (x : ℕ) (hx : x < p) (hxz : p ≤ x + z) :
      (x + z) % p = x + z - p := by
    rw [Nat.mod_eq_sub_mod hxz, Nat.mod_eq_of_lt (by omega)]
  by_cases ha : p ≤ a + z
  · rw [hwrap a (by omega) ha, hwrap c hc (by omega)] at h
    unfold badLength at h h₃
    omega
  by_cases hb : p ≤ b + z
  · rw [Nat.mod_eq_of_lt (by omega : a + z < p), hwrap b (by omega) hb] at h
    unfold badLength at h h₁
    omega
  by_cases hd : p ≤ c + z
  · rw [Nat.mod_eq_of_lt (by omega : b + z < p), hwrap c hc hd] at h
    unfold badLength at h h₂
    omega
  · rw [Nat.mod_eq_of_lt (by omega : a + z < p), Nat.mod_eq_of_lt (by omega : c + z < p)] at h
    unfold badLength at h h₃
    omega

/-- Each leaf supplies up to three times, and each internal node bisects
the longer of the two phase intervals. -/
inductive CyclicGateTree where
  | times (a b c : ℕ)
  | split (left right : CyclicGateTree)

abbrev goodAtBox (p v t lo hi : ℕ) : Prop :=
  let r := (t * v + lo) % p
  badLength p ≤ r ∧ r + hi < p + lo

theorem goodAtBox_sound {p v t lo hi z : ℕ} (h : goodAtBox p v t lo hi)
    (hlo : lo ≤ z) (hhi : z ≤ hi) : badLength p ≤ (t * v + z) % p := by
  let r := (t * v + lo) % p
  change badLength p ≤ r ∧ r + hi < p + lo at h
  have hr : r + (z - lo) < p := by omega
  have heq : (t * v + z) % p = r + (z - lo) := by
    have hx : t * v + z = t * v + lo + (z - lo) := by omega
    rw [hx, ← Nat.mod_add_mod (t * v + lo) p, Nat.mod_eq_of_lt hr]
  omega

private abbrev goodTime (p : ℕ) (v : Fin 4 → ℕ) (l₁ h₁ l₂ h₂ t : ℕ) : Prop :=
  t < p ∧ badLength p ≤ (t * v 0) % p ∧ goodAtBox p (v 1) t l₁ h₁ ∧
    goodAtBox p (v 2) t l₂ h₂

abbrev spreadTimes (p v a b c : ℕ) : Prop :=
  let x := (a * v) % p
  let y := (b * v) % p
  let z := (c * v) % p
  x ≤ y ∧ y ≤ z ∧ y - x ≤ p - badLength p ∧ z - y ≤ p - badLength p ∧
    p + x - z ≤ p - badLength p

private def checkCyclicTree (p : ℕ) (v : Fin 4 → ℕ) (l₁ h₁ l₂ h₂ : ℕ) :
    CyclicGateTree → Bool
  | .times a b c => decide (goodTime p v l₁ h₁ l₂ h₂ a ∧
      goodTime p v l₁ h₁ l₂ h₂ b ∧ goodTime p v l₁ h₁ l₂ h₂ c ∧
      spreadTimes p (v 3) a b c)
  | .split left right =>
      if h₂ - l₂ ≤ h₁ - l₁ then
        let mid := (l₁ + h₁) / 2
        checkCyclicTree p v l₁ mid l₂ h₂ left &&
          checkCyclicTree p v (mid + 1) h₁ l₂ h₂ right
      else
        let mid := (l₂ + h₂) / 2
        checkCyclicTree p v l₁ h₁ l₂ mid left &&
          checkCyclicTree p v l₁ h₁ (mid + 1) h₂ right

/-- Check a certificate on the full two-dimensional phase box. -/
def CyclicGateTree.check (p : ℕ) (v : Fin 4 → ℕ) (tree : CyclicGateTree) : Bool :=
  checkCyclicTree p v 0 (p - 1) 0 (p - 1) tree

private theorem checkCyclicTree_sound {p : ℕ} (hp : 0 < p) (v : Fin 4 → ℕ)
    (tree : CyclicGateTree) (z : Fin 4 → ℕ) (hz : z 0 = 0) (hz₃ : z 3 < p)
    (l₁ h₁ l₂ h₂ : ℕ) (hl₁ : l₁ ≤ z 1) (hh₁ : z 1 ≤ h₁)
    (hl₂ : l₂ ≤ z 2) (hh₂ : z 2 ≤ h₂)
    (hc : checkCyclicTree p v l₁ h₁ l₂ h₂ tree = true) :
    ∃ k < p, ∀ i, badLength p ≤ (k * v i + z i) % p := by
  induction tree generalizing l₁ h₁ l₂ h₂ with
  | times a b c =>
    have h := of_decide_eq_true hc
    have finish (t : ℕ) (ht : goodTime p v l₁ h₁ l₂ h₂ t)
        (ht₃ : badLength p ≤ (t * v 3 + z 3) % p) :
        ∃ k < p, ∀ i, badLength p ≤ (k * v i + z i) % p := by
      refine ⟨t, ht.1, fun i => ?_⟩
      fin_cases i
      · simpa [hz] using ht.2.1
      · exact goodAtBox_sound ht.2.2.1 hl₁ hh₁
      · exact goodAtBox_sound ht.2.2.2 hl₂ hh₂
      · exact ht₃
    have hs := h.2.2.2
    have hc' : (c * v 3) % p < p := Nat.mod_lt _ hp
    have ht := one_of_three_cyclic hs.1 hs.2.1 hc' hz₃ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    simp only [Nat.mod_add_mod] at ht
    rcases ht with ha | hb | hc
    · exact finish a h.1 ha
    · exact finish b h.2.1 hb
    · exact finish c h.2.2.1 hc
  | split a b iha ihb =>
    by_cases hs : h₂ - l₂ ≤ h₁ - l₁
    · simp only [checkCyclicTree, hs, ite_true, Bool.and_eq_true] at hc
      by_cases hleft : z 1 ≤ (l₁ + h₁) / 2
      · exact iha _ _ _ _ hl₁ hleft hl₂ hh₂ hc.1
      · exact ihb _ _ _ _ (by omega) hh₁ hl₂ hh₂ hc.2
    · simp only [checkCyclicTree, hs, ite_false, Bool.and_eq_true] at hc
      by_cases hleft : z 2 ≤ (l₂ + h₂) / 2
      · exact iha _ _ _ _ hl₁ hh₁ hl₂ hleft hc.1
      · exact ihb _ _ _ _ hl₁ hh₁ (by omega) hh₂ hc.2

/-- A checked two-dimensional phase partition proves cyclic coverage with
arbitrary phase offsets for all four runners. -/
theorem cyclicCoverage_of_gateTree {p : ℕ} [NeZero p] (v : Fin 4 → ℕ)
    (u : Units (ZMod p)) (hu : (u : ZMod p) = (v 0 : ZMod p))
    (tree : CyclicGateTree) (hc : tree.check p v = true) :
    CyclicCoverage p (fun i => (v i : ZMod p)) := by
  apply cyclicCoverage_of_zero_phase u hu
  intro z hz
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have hz' (i : Fin 4) : (z i).val < p := ZMod.val_lt _
  have hz₀ : (z 0).val = 0 := by simp [hz]
  obtain ⟨k, hk, hkz⟩ := checkCyclicTree_sound hp v tree (fun i => (z i).val)
    hz₀ (hz' 3) 0 (p - 1) 0 (p - 1) (Nat.zero_le _) (by have := hz' 1; omega)
    (Nat.zero_le _) (by have := hz' 2; omega) hc
  refine ⟨(k : ZMod p), fun i => ?_⟩
  rw [ZMod.val_add, ZMod.val_mul, ZMod.val_cast_of_lt hk, ZMod.val_natCast,
    Nat.mul_mod_mod, Nat.mod_add_mod]
  exact hkz i


/-- Read a preorder encoding of a binary tree. A zero digit denotes a
split. A positive digit encodes three time indices in radix `p`. -/
def decodeCyclicTree (p : ℕ) : ℕ → ℕ → Option (CyclicGateTree × ℕ)
  | 0, _ => none
  | fuel + 1, data => do
      if data = 0 then none else
        let base := p ^ 3 + 1
        let word := data % base
        let rest := data / base
        if word = 0 then
          let (left, rest') ← decodeCyclicTree p fuel rest
          let (right, rest'') ← decodeCyclicTree p fuel rest'
          some (.split left right, rest'')
        else
          let w := word - 1
          some (.times (w / (p ^ 2)) (w / p % p) (w % p), rest)

/-- Check the decoded partition without trusting the source of the data. -/
def packedCyclicGateCheck (p : ℕ) (v : Fin 4 → ℕ) (data : ℕ) : Bool :=
  match decodeCyclicTree p 32 data with
  | some (tree, 0) => tree.check p v
  | _ => false

theorem cyclicCoverage_of_packedGate {p : ℕ} [NeZero p] (v : Fin 4 → ℕ)
    (u : Units (ZMod p)) (hu : (u : ZMod p) = (v 0 : ZMod p))
    (data : ℕ) (hc : packedCyclicGateCheck p v data = true) :
    CyclicCoverage p (fun i => (v i : ZMod p)) := by
  unfold packedCyclicGateCheck at hc
  split at hc
  · exact cyclicCoverage_of_gateTree v u hu _ hc
  · contradiction

/-- Decode the last three entries of a normalized speed vector. -/
def packedCyclicSpeeds (p key : ℕ) : Fin 4 → ℕ := ![1, key / p ^ 2, key / p % p, key % p]

/-- Check every packed certificate in a shard of residue classes. -/
def packedCyclicGateCheckShard (p : ℕ) (data : List (ℕ × ℕ)) : Bool :=
  data.all fun (key, cert) => packedCyclicGateCheck p (packedCyclicSpeeds p key) cert

theorem cyclicCoverage_of_packedGateShard {p : ℕ} [NeZero p] {key : ℕ}
    (data : List (ℕ × ℕ)) (hc : packedCyclicGateCheckShard p data = true)
    (hm : ∃ cert, (key, cert) ∈ data) :
    CyclicCoverage p (fun i => (packedCyclicSpeeds p key i : ZMod p)) := by
  obtain ⟨cert, hcert⟩ := hm
  exact cyclicCoverage_of_packedGate _ 1 (by simp [packedCyclicSpeeds]) cert
    (List.all_eq_true.mp hc (key, cert) hcert)

end Research
