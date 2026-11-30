import Research.GateBoxes

namespace Research

private def compareSwap (v : Fin 4 → ℕ) (i j : Fin 4) : Fin 4 → ℕ :=
  if v j < v i then v ∘ Equiv.swap i j else v

private def speedOrder : List (Fin 4 × Fin 4) :=
  [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]

private def orderSpeeds (v : Fin 4 → ℕ) : Fin 4 → ℕ :=
  speedOrder.foldl (fun w (i, j) => compareSwap w i j) v

private theorem orderSpeeds_perm (v : Fin 4 → ℕ) :
    ∃ e : Fin 4 ≃ Fin 4, orderSpeeds v = v ∘ e := by
  unfold orderSpeeds
  generalize speedOrder = steps
  induction steps generalizing v with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons ij steps ih =>
    obtain ⟨i, j⟩ := ij
    simp only [List.foldl_cons]
    obtain ⟨e, he⟩ := ih (compareSwap v i j)
    by_cases h : v j < v i
    · exact ⟨e.trans (Equiv.swap i j),
        by simpa [compareSwap, h, Function.comp_def] using he⟩
    · exact ⟨e, by simpa [compareSwap, h] using he⟩

private def negateResidue (p x : ℕ) : Bool := decide (p < 2 * (x % p))

private def foldedResidue (p x : ℕ) : ℕ :=
  if negateResidue p x then p - x % p else x % p

private theorem foldedResidue_lt {p : ℕ} (x : ℕ) (hp : 0 < p) :
    foldedResidue p x < p := by
  have hx := Nat.mod_lt x hp
  unfold foldedResidue
  split
  · simp [negateResidue] at *
    omega
  · exact hx

private theorem cast_foldedResidue {p : ℕ} (x : ℕ) (hp : 0 < p) :
    (foldedResidue p x : ZMod p) =
      if negateResidue p x then -(x : ZMod p) else (x : ZMod p) := by
  unfold foldedResidue
  split
  · rw [Nat.cast_sub (Nat.mod_lt x hp).le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  · rw [ZMod.natCast_mod]

private def residueRepresentative (p f : ℕ) (v : Fin 4 → ℕ) : Fin 4 → ℕ :=
  orderSpeeds (fun i => foldedResidue p (f * v i))

private def encodeSpeeds (p : ℕ) (v : Fin 4 → ℕ) : ℕ :=
  (v 1 * p + v 2) * p + v 3

private theorem packedCyclicSpeeds_encode {p : ℕ} (hp : 0 < p) (v : Fin 4 → ℕ)
    (h₀ : v 0 = 1) (h : ∀ i, v i < p) :
    packedCyclicSpeeds p (encodeSpeeds p v) = v := by
  set d := encodeSpeeds p v
  have hdiv : d / p = v 1 * p + v 2 := by
    dsimp [d, encodeSpeeds]
    rw [Nat.mul_comm _ p, Nat.mul_add_div hp, Nat.div_eq_of_lt (h 3), Nat.add_zero]
  have hdiv₂ : d / p ^ 2 = v 1 := by
    rw [pow_two, ← Nat.div_div_eq_div_mul, hdiv, Nat.mul_comm _ p,
      Nat.mul_add_div hp, Nat.div_eq_of_lt (h 2), Nat.add_zero]
  have hmod : d / p % p = v 2 := by
    rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (h 2)]
  have hmod₃ : d % p = v 3 := by
    dsimp [d, encodeSpeeds]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (h 3)]
  funext i
  fin_cases i
  · exact h₀.symm
  · exact hdiv₂
  · exact hmod
  · exact hmod₃

/-- Normalize the residue tuple by a trial multiplier, then fold signs and
sort. A candidate only needs to be used when its first entry is one. -/
def cyclicLookupKey (p f : ℕ) (v : Fin 4 → ℕ) : Option ℕ :=
  let w := residueRepresentative p f v
  if w 0 = 1 then some (encodeSpeeds p w) else none

/-- Search four trial multipliers. Incorrect or non-invertible trials are
harmless because acceptance depends on the certified representative. -/
def cyclicLookupKeys (p : ℕ) (v : Fin 4 → ℕ) : List ℕ :=
  (List.finRange 4).filterMap fun i => cyclicLookupKey p (Nat.powMod (v i) (p - 2) p) v

theorem cyclicCoverage_of_lookupKey {p f key : ℕ} [NeZero p] {v : Fin 4 → ℕ}
    (hk : cyclicLookupKey p f v = some key)
    (hc : CyclicCoverage p (fun i => (packedCyclicSpeeds p key i : ZMod p))) :
    CyclicCoverage p (fun i => (v i : ZMod p)) := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  let w := residueRepresentative p f v
  by_cases h₀ : w 0 = 1
  · have hk' : encodeSpeeds p w = key := by simpa [cyclicLookupKey, w, h₀] using hk
    obtain ⟨e, he⟩ := orderSpeeds_perm (fun i => foldedResidue p (f * v i))
    change w = _ at he
    have hlt (i : Fin 4) : w i < p := by
      rw [he]
      exact foldedResidue_lt _ hp
    rw [← hk', packedCyclicSpeeds_encode hp w h₀ hlt, he] at hc
    have hc' := CyclicCoverage.of_reindex e (v := fun i => (foldedResidue p (f * v i) : ZMod p)) hc
    have hs :
        CyclicCoverage p (fun i => if negateResidue p (f * v i) then
          -((f : ZMod p) * (v i : ZMod p)) else (f : ZMod p) * (v i : ZMod p)) := by
      convert hc' using 1
      funext i
      simpa only [Nat.cast_mul] using (cast_foldedResidue (f * v i) hp).symm
    intro z
    obtain ⟨k, hkz⟩ := (CyclicCoverage.of_signs (fun i => negateResidue p (f * v i)) hs) z
    exact ⟨k * (f : ZMod p), fun i => by simpa only [mul_assoc] using hkz i⟩
  · simp [cyclicLookupKey, w, h₀] at hk

/-- Every checked residue table entry is valid for its corresponding
unreduced velocity tuple. -/
theorem cyclicCoverage_of_lookupKeys {p key : ℕ} [NeZero p] {v : Fin 4 → ℕ}
    (hk : key ∈ cyclicLookupKeys p v)
    (hc : CyclicCoverage p (fun i => (packedCyclicSpeeds p key i : ZMod p))) :
    CyclicCoverage p (fun i => (v i : ZMod p)) := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hk
  exact cyclicCoverage_of_lookupKey (f := Nat.powMod (v i) (p - 2) p) hi hc

/-- Certificates are grouped in shards to keep each closed kernel calculation
small. Table membership can be established independently of the certificates. -/
theorem cyclicCoverage_of_table {p key : ℕ} [NeZero p]
    (shards : List (List (ℕ × ℕ)))
    (hc : shards.all (packedCyclicGateCheckShard p) = true)
    (hm : ∃ shard ∈ shards, ∃ cert, (key, cert) ∈ shard) :
    CyclicCoverage p (fun i => (packedCyclicSpeeds p key i : ZMod p)) := by
  obtain ⟨shard, hshard, hcert⟩ := hm
  exact cyclicCoverage_of_packedGateShard shard (List.all_eq_true.mp hc shard hshard) hcert


/-- An index branches on residue keys and stores checked data at the leaves. -/
inductive GateShardTree where
  | leaf (rows : List (ℕ × ℕ))
  | bitLeaf (base span mask : ℕ) (rows : List (ℕ × ℕ))
  | branch (cut : ℕ) (left right : GateShardTree)

private def keyMask (base : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | row :: rest =>
    (if base ≤ row.1 then 2 ^ (row.1 - base) else 0) ||| keyMask base rest

private theorem keyMask_mem {base key : ℕ} {rows : List (ℕ × ℕ)}
    (hbase : base ≤ key) (hbit : (keyMask base rows).testBit (key - base) = true) :
    ∃ cert, (key, cert) ∈ rows := by
  induction rows with
  | nil => simp [keyMask] at hbit
  | cons row rows ih =>
    simp only [keyMask, Nat.testBit_or, Bool.or_eq_true_iff] at hbit
    rcases hbit with hhead | htail
    · split at hhead
      · rw [Nat.testBit_two_pow, decide_eq_true_eq] at hhead
        obtain ⟨k, cert⟩ := row
        have hk : k = key := by simp at hhead; omega
        subst k
        exact ⟨cert, List.mem_cons_self⟩
      · simp at hhead
    · obtain ⟨cert, hm⟩ := ih htail
      exact ⟨cert, List.mem_cons_of_mem _ hm⟩

/-- Check all leaves. The correctness of a successful lookup depends only
on its leaf being checked, without an ordering assumption on the index. -/
def GateShardTree.check (p : ℕ) : GateShardTree → Bool
  | .leaf rows => packedCyclicGateCheckShard p rows
  | .bitLeaf base _ mask rows =>
    (mask == keyMask base rows) && packedCyclicGateCheckShard p rows
  | .branch _ left right => left.check p && right.check p

def GateShardTree.contains (tree : GateShardTree) (key : ℕ) : Bool :=
  match tree with
  | .leaf rows => rows.any fun row => row.1 == key
  | .bitLeaf base span mask _ =>
    decide (base ≤ key ∧ key < base + span) && mask / (2 ^ (key - base)) % 2 == 1
  | .branch cut left right => if key < cut then left.contains key else right.contains key

theorem cyclicCoverage_of_shardTree {p key : ℕ} [NeZero p]
    (tree : GateShardTree) (hc : tree.check p = true) (hm : tree.contains key = true) :
    CyclicCoverage p (fun i => (packedCyclicSpeeds p key i : ZMod p)) := by
  induction tree with
  | leaf rows =>
    obtain ⟨⟨k, cert⟩, hrow, hkey⟩ := List.any_eq_true.mp hm
    have heq : k = key := by simpa using hkey
    subst k
    exact cyclicCoverage_of_packedGateShard rows hc ⟨cert, hrow⟩
  | bitLeaf base span mask rows =>
    have hc' : mask = keyMask base rows ∧ packedCyclicGateCheckShard p rows = true := by
      simpa [GateShardTree.check, Bool.and_eq_true] using hc
    have hm' : (base ≤ key ∧ key < base + span) ∧ mask / (2 ^ (key - base)) % 2 = 1 := by
      simpa [GateShardTree.contains, Bool.and_eq_true] using hm
    have hbit : (keyMask base rows).testBit (key - base) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hc'.1, decide_eq_true_eq]
      exact hm'.2
    exact cyclicCoverage_of_packedGateShard rows hc'.2 (keyMask_mem hm'.1.1 hbit)
  | branch cut left right hl hr =>
    simp only [GateShardTree.check, Bool.and_eq_true] at hc
    by_cases hk : key < cut
    · exact hl hc.1 (by simpa [GateShardTree.contains, hk] using hm)
    · exact hr hc.2 (by simpa [GateShardTree.contains, hk] using hm)

def canonicalCyclicKey (p : ℕ) (v : Fin 4 → ℕ) : Option ℕ :=
  (cyclicLookupKeys p v).min?

/-- Test normalized velocity residues in a prechecked table. -/
def indexedCyclicGate (p : ℕ) (tree : GateShardTree) (v : Fin 4 → ℕ) : Bool :=
  match canonicalCyclicKey p v with
  | none => false
  | some key => tree.contains key

theorem cyclicCoverage_of_indexedGate {p : ℕ} [NeZero p]
    (v : Fin 4 → ℕ) (tree : GateShardTree) (hc : tree.check p = true)
    (hm : indexedCyclicGate p tree v = true) :
    CyclicCoverage p (fun i => (v i : ZMod p)) := by
  unfold indexedCyclicGate at hm
  split at hm
  · contradiction
  · rename_i key hkey
    exact cyclicCoverage_of_lookupKeys (List.min?_mem hkey) (cyclicCoverage_of_shardTree tree hc hm)


/-- Equality up to permutation, independent sign choices, and multiplication
by a nonzero residue. -/
def SignedGateOrbit (p : ℕ) (v w : Fin 4 → ZMod p) : Prop :=
  ∃ e : Fin 4 ≃ Fin 4, ∃ a : ZMod p, a ≠ 0 ∧
    ∀ i, v (e i) = a * w i ∨ v (e i) = -(a * w i)

theorem SignedGateOrbit.trans {p : ℕ} [Fact p.Prime] {v w x : Fin 4 → ZMod p}
    (h : SignedGateOrbit p v w) (h' : SignedGateOrbit p w x) :
    SignedGateOrbit p v x := by
  obtain ⟨e, a, ha, he⟩ := h
  obtain ⟨f, b, hb, hf⟩ := h'
  refine ⟨f.trans e, a * b, mul_ne_zero ha hb, fun i => ?_⟩
  change v (e (f i)) = a * b * x i ∨ v (e (f i)) = -(a * b * x i)
  rcases he (f i) with h | h <;> rcases hf i with h' | h' <;>
    rw [h, h'] <;> simp [mul_assoc]

theorem SignedGateOrbit.symm {p : ℕ} [Fact p.Prime] {v w : Fin 4 → ZMod p}
    (h : SignedGateOrbit p v w) : SignedGateOrbit p w v := by
  obtain ⟨e, a, ha, he⟩ := h
  refine ⟨e.symm, a⁻¹, inv_ne_zero ha, fun i => ?_⟩
  have hi := he (e.symm i)
  rw [e.apply_symm_apply] at hi
  rcases hi with hi | hi
  · left
    rw [hi, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · right
    rw [hi, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private theorem key_orbit {p f key : ℕ} [Fact p.Prime] {v : Fin 4 → ℕ}
    (hk : cyclicLookupKey p f v = some key) :
    SignedGateOrbit p (fun i => (v i : ZMod p))
      (fun i => (packedCyclicSpeeds p key i : ZMod p)) := by
  have hp := (Fact.out : p.Prime).pos
  let w := residueRepresentative p f v
  by_cases h₀ : w 0 = 1
  · have hk' : encodeSpeeds p w = key := by simpa [cyclicLookupKey, w, h₀] using hk
    obtain ⟨e, he⟩ := orderSpeeds_perm (fun i => foldedResidue p (f * v i))
    change w = _ at he
    have hlt (i : Fin 4) : w i < p := by
      rw [he]
      exact foldedResidue_lt _ hp
    rw [← hk', packedCyclicSpeeds_encode hp w h₀ hlt]
    have hw (i : Fin 4) : (w i : ZMod p) = if negateResidue p (f * v (e i)) then
        -((f : ZMod p) * (v (e i) : ZMod p)) else (f : ZMod p) * (v (e i) : ZMod p) := by
      rw [he]
      simpa only [Function.comp_apply, Nat.cast_mul] using cast_foldedResidue (f * v (e i)) hp
    have hf : (f : ZMod p) ≠ 0 := by
      intro hf
      have hz := hw 0
      simp [h₀, hf] at hz
    refine ⟨e, (f : ZMod p)⁻¹, inv_ne_zero hf, fun i => ?_⟩
    change (v (e i) : ZMod p) = (f : ZMod p)⁻¹ * (w i : ZMod p) ∨
      (v (e i) : ZMod p) = -((f : ZMod p)⁻¹ * (w i : ZMod p))
    by_cases hi : negateResidue p (f * v (e i)) = true
    · right
      rw [hw, ite_eq_left hi, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]
    · left
      rw [hw, ite_eq_right hi, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  · simp [cyclicLookupKey, w, h₀] at hk

theorem canonicalCyclicKey_orbit {p key : ℕ} [Fact p.Prime] {v w : Fin 4 → ℕ}
    (hv : canonicalCyclicKey p v = some key) (hw : canonicalCyclicKey p w = some key) :
    SignedGateOrbit p (fun i => (v i : ZMod p)) (fun i => (w i : ZMod p)) := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp (List.min?_mem hv)
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp (List.min?_mem hw)
  exact (key_orbit hi).trans (key_orbit hj).symm

private theorem compareSwap_left (v : Fin 4 → ℕ) (i j : Fin 4) :
    compareSwap v i j i = min (v i) (v j) := by
  by_cases h : v j < v i
  · simp [compareSwap, h, min_eq_right h.le]
  · simp [compareSwap, h, min_eq_left (le_of_not_gt h)]

private theorem compareSwap_right (v : Fin 4 → ℕ) (i j : Fin 4) :
    compareSwap v i j j = max (v i) (v j) := by
  by_cases h : v j < v i
  · simp [compareSwap, h, max_eq_left h.le]
  · simp [compareSwap, h, max_eq_right (le_of_not_gt h)]

private theorem compareSwap_other (v : Fin 4 → ℕ) {i j k : Fin 4} (hi : k ≠ i) (hj : k ≠ j) :
    compareSwap v i j k = v k := by
  by_cases h : v j < v i <;> simp [compareSwap, h, Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem orderSpeeds_ordered (v : Fin 4 → ℕ) :
    orderSpeeds v 0 ≤ orderSpeeds v 1 ∧ orderSpeeds v 1 ≤ orderSpeeds v 2 ∧
      orderSpeeds v 2 ≤ orderSpeeds v 3 := by
  simp (disch := decide) only [orderSpeeds, speedOrder, List.foldl_cons, List.foldl_nil,
    compareSwap_left, compareSwap_right, compareSwap_other]
  omega

private theorem foldedResidue_le_half {p : ℕ} (x : ℕ) (hp : 0 < p) :
    foldedResidue p x ≤ p / 2 := by
  have hx := Nat.mod_lt x hp
  unfold foldedResidue
  split <;> simp [negateResidue] at * <;> omega

theorem exists_ordered_residues {p : ℕ} [Fact p.Prime] (v : Fin 4 → ℕ)
    (h₀ : ∀ i, (v i : ZMod p) ≠ 0)
    (hpair : ∀ i j, i ≠ j → (v i : ZMod p) ≠ (v j : ZMod p) ∧
      (v i : ZMod p) ≠ -(v j : ZMod p)) :
    ∃ a b c f : ℕ, 1 < a ∧ a < b ∧ b < c ∧ c ≤ p / 2 ∧
      residueRepresentative p f v = ![1, a, b, c] := by
  let F : ZMod p := (v 0 : ZMod p)⁻¹
  let f := F.val
  let r (i : Fin 4) := foldedResidue p (f * v i)
  let w := orderSpeeds r
  have hp := (Fact.out : p.Prime).pos
  have hp₂ := (Fact.out : p.Prime).two_le
  obtain ⟨e, he⟩ := orderSpeeds_perm r
  change w = _ at he
  have hf : (f : ZMod p) = F := ZMod.natCast_zmod_val F
  have hF : F ≠ 0 := inv_ne_zero (h₀ 0)
  have hr (i : Fin 4) : (r i : ZMod p) = if negateResidue p (f * v i) then
      -(F * (v i : ZMod p)) else F * (v i : ZMod p) := by
    simpa only [r, Nat.cast_mul, hf] using cast_foldedResidue (f * v i) hp
  have hr₀ (i : Fin 4) : r i ≠ 0 := by
    intro hi
    have hr' := hr i
    by_cases hneg : negateResidue p (f * v i) = true <;>
      simp [hi, hneg, hF, h₀ i] at hr'
  have hri : Function.Injective r := by
    intro i j hij
    by_contra! hne
    have hc : (r i : ZMod p) = (r j : ZMod p) := by rw [hij]
    rw [hr, hr] at hc
    by_cases hi : negateResidue p (f * v i) = true <;>
      by_cases hj : negateResidue p (f * v j) = true <;> simp only [hi, hj, ite_true, ite_false] at hc
    · exact (hpair i j hne).1 (mul_left_cancel₀ hF (neg_injective hc))
    · exact (hpair i j hne).2 (mul_left_cancel₀ hF (by simpa [mul_neg] using congrArg Neg.neg hc))
    · exact (hpair i j hne).2 (mul_left_cancel₀ hF (by simpa [mul_neg] using hc))
    · exact (hpair i j hne).1 (mul_left_cancel₀ hF hc)
  have hwi : Function.Injective w := by
    rw [he]
    exact hri.comp e.injective
  have hfirst : r 0 = 1 := by
    have hx : (f * v 0) % p = 1 := by
      rw [← ZMod.val_natCast, Nat.cast_mul, hf]
      change ((v 0 : ZMod p)⁻¹ * (v 0 : ZMod p)).val = 1
      rw [inv_mul_cancel₀ (h₀ 0)]
      rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (by omega)
    simp [r, foldedResidue, negateResidue, hx, show ¬ p < 2 * 1 from by omega]
  have horder := orderSpeeds_ordered r
  change w 0 ≤ w 1 ∧ w 1 ≤ w 2 ∧ w 2 ≤ w 3 at horder
  have hmin (i : Fin 4) : w 0 ≤ w i := by
    fin_cases i
    · exact le_rfl
    · exact horder.1
    · exact horder.1.trans horder.2.1
    · exact horder.1.trans (horder.2.1.trans horder.2.2)
  have hw₀ : w 0 = 1 := by
    have herr : w (e.symm 0) = 1 := by simpa [he, Function.comp_def] using hfirst
    have hn : w 0 ≠ 0 := by rw [he]; exact hr₀ _
    have hle' := hmin (e.symm 0)
    rw [herr] at hle'
    omega
  have hs : w 0 < w 1 ∧ w 1 < w 2 ∧ w 2 < w 3 := by
    have h01 := hwi.ne (by decide : (0 : Fin 4) ≠ 1)
    have h12 := hwi.ne (by decide : (1 : Fin 4) ≠ 2)
    have h23 := hwi.ne (by decide : (2 : Fin 4) ≠ 3)
    omega
  have hh : w 3 ≤ p / 2 := by rw [he]; exact foldedResidue_le_half _ hp
  refine ⟨w 1, w 2, w 3, f, by omega, hs.2.1, hs.2.2, hh, ?_⟩
  change w = _
  funext i
  fin_cases i
  · exact hw₀
  · rfl
  · rfl
  · rfl


/-- The four noncolliding exceptional orbits for both certified primes. -/
def fourGateTemplates : List (Fin 4 → ℕ) :=
  [![1, 2, 3, 4], ![1, 3, 4, 6], ![1, 3, 4, 7], ![2, 3, 5, 7]]

/-- Check the normalized representatives with first entry one and second
entry `a`, permitting the four designated projective exceptions. -/
def noncollidingGateSlice (p : ℕ) (tree : GateShardTree) (a : ℕ) : Bool :=
  (List.range' (a + 1) (p / 2 - a)).all fun b =>
    (List.range' (b + 1) (p / 2 - b)).all fun c =>
      match canonicalCyclicKey p ![1, a, b, c] with
      | none => false
      | some key =>
        tree.contains key || fourGateTemplates.any fun w => canonicalCyclicKey p w == some key

set_option maxHeartbeats 1250000 in
theorem fourGate_noncolliding {p : ℕ} [Fact p.Prime] (v : Fin 4 → ℕ)
    (tree : GateShardTree) (hcheck : tree.check p = true)
    (hslices : ∀ a, 2 ≤ a → a + 2 ≤ p / 2 → noncollidingGateSlice p tree a = true)
    (h₀ : ∀ i, (v i : ZMod p) ≠ 0)
    (hpair : ∀ i j, i ≠ j → (v i : ZMod p) ≠ (v j : ZMod p) ∧
      (v i : ZMod p) ≠ -(v j : ZMod p)) :
    CyclicCoverage p (fun i => (v i : ZMod p)) ∨
      ∃ w ∈ fourGateTemplates, SignedGateOrbit p (fun i => (v i : ZMod p))
        (fun i => (w i : ZMod p)) := by
  obtain ⟨a, b, c, f, ha, hb, hc, hcp, hw⟩ := exists_ordered_residues v h₀ hpair
  let w : Fin 4 → ℕ := ![1, a, b, c]
  let key₀ := encodeSpeeds p w
  have hk₀ : cyclicLookupKey p f v = some key₀ := by
    simp [cyclicLookupKey, hw, key₀, w]
  have hp := (Fact.out : p.Prime).pos
  have hwp (i : Fin 4) : w i < p := by
    have h₁ : w 0 < p := (Fact.out : p.Prime).one_lt
    have h₂ : w 1 < p := by change a < p; omega
    have h₃ : w 2 < p := by change b < p; omega
    have h₄ : w 3 < p := by change c < p; omega
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  have hdec : packedCyclicSpeeds p key₀ = w :=
    packedCyclicSpeeds_encode hp w rfl hwp
  have hslice := hslices a (by omega) (by omega)
  have hbmem : b ∈ List.range' (a + 1) (p / 2 - a) := by
    exact List.mem_range'.mpr ⟨b - (a + 1), by omega, by omega⟩
  have hcmem : c ∈ List.range' (b + 1) (p / 2 - b) := by
    exact List.mem_range'.mpr ⟨c - (b + 1), by omega, by omega⟩
  unfold noncollidingGateSlice at hslice
  have htest := List.all_eq_true.mp (List.all_eq_true.mp hslice b hbmem) c hcmem
  change (match canonicalCyclicKey p w with
    | none => false
    | some key => tree.contains key ||
        fourGateTemplates.any fun x => canonicalCyclicKey p x == some key) = true at htest
  cases hkey : canonicalCyclicKey p w with
  | none => simp [hkey] at htest
  | some key =>
    rw [hkey] at htest
    rcases Bool.or_eq_true_iff.mp htest with hgood | hbad
    · left
      apply cyclicCoverage_of_lookupKey hk₀
      rw [hdec]
      exact cyclicCoverage_of_lookupKeys (List.min?_mem hkey)
        (cyclicCoverage_of_shardTree tree hcheck hgood)
    · obtain ⟨x, hx, hmatch⟩ := List.any_eq_true.mp hbad
      have hmatch' : canonicalCyclicKey p x = some key := by simpa using hmatch
      refine Or.inr ⟨x, hx, ?_⟩
      have horbit := key_orbit hk₀
      rw [hdec] at horbit
      exact horbit.trans (canonicalCyclicKey_orbit hkey hmatch')


private def digitCheck {α : Type} (base : ℕ) (accept : α → ℕ → Bool) :
    List α → ℕ → Bool
  | [], _ => true
  | x :: xs, code => accept x (code % base) && digitCheck base accept xs (code / base)

private theorem digitCheck_sound {α : Type} {base : ℕ} {accept : α → ℕ → Bool}
    {xs : List α} {code : ℕ} {x : α}
    (h : digitCheck base accept xs code = true) (hm : x ∈ xs) :
    ∃ d, accept x d = true := by
  induction xs generalizing code with
  | nil => simp at hm
  | cons y ys ih =>
    simp only [digitCheck, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with heq | hm
    · subst x
      exact ⟨_, h.1⟩
    · exact ih h.2 hm

private def slicePairs (p a : ℕ) : List (ℕ × ℕ) :=
  (List.range' (a + 1) (p / 2 - a)).flatMap fun b =>
    (List.range' (b + 1) (p / 2 - b)).map fun c => (b, c)

/-- The code supplies one trial multiplier for each normalized residue tuple.
The checker verifies both the resulting key and its classification. -/
def encodedGateSlice (p : ℕ) (tree : GateShardTree) (a code : ℕ) : Bool :=
  digitCheck p (fun (b, c) trial =>
    match cyclicLookupKey p trial ![1, a, b, c] with
    | none => false
    | some key =>
      tree.contains key || fourGateTemplates.any fun w => canonicalCyclicKey p w == some key)
    (slicePairs p a) code

set_option maxHeartbeats 1250000 in
theorem fourGate_noncolliding_encoded {p : ℕ} [Fact p.Prime] (v : Fin 4 → ℕ)
    (tree : GateShardTree) (hcheck : tree.check p = true)
    (codes : ℕ → ℕ)
    (hslices : ∀ a, 2 ≤ a → a + 2 ≤ p / 2 →
      encodedGateSlice p tree a (codes a) = true)
    (h₀ : ∀ i, (v i : ZMod p) ≠ 0)
    (hpair : ∀ i j, i ≠ j → (v i : ZMod p) ≠ (v j : ZMod p) ∧
      (v i : ZMod p) ≠ -(v j : ZMod p)) :
    CyclicCoverage p (fun i => (v i : ZMod p)) ∨
      ∃ w ∈ fourGateTemplates, SignedGateOrbit p (fun i => (v i : ZMod p))
        (fun i => (w i : ZMod p)) := by
  obtain ⟨a, b, c, f, ha, hb, hc, hcp, hw⟩ := exists_ordered_residues v h₀ hpair
  let w : Fin 4 → ℕ := ![1, a, b, c]
  let key₀ := encodeSpeeds p w
  have hk₀ : cyclicLookupKey p f v = some key₀ := by
    simp [cyclicLookupKey, hw, key₀, w]
  have hp := (Fact.out : p.Prime).pos
  have hwp (i : Fin 4) : w i < p := by
    have h₁ : w 0 < p := (Fact.out : p.Prime).one_lt
    have h₂ : w 1 < p := by change a < p; omega
    have h₃ : w 2 < p := by change b < p; omega
    have h₄ : w 3 < p := by change c < p; omega
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  have hdec : packedCyclicSpeeds p key₀ = w :=
    packedCyclicSpeeds_encode hp w rfl hwp
  have hslice := hslices a (by omega) (by omega)
  have hbmem : b ∈ List.range' (a + 1) (p / 2 - a) := by
    exact List.mem_range'.mpr ⟨b - (a + 1), by omega, by omega⟩
  have hcmem : c ∈ List.range' (b + 1) (p / 2 - b) := by
    exact List.mem_range'.mpr ⟨c - (b + 1), by omega, by omega⟩
  have hmem : (b, c) ∈ slicePairs p a := by
    exact List.mem_flatMap.mpr ⟨b, hbmem, List.mem_map.mpr ⟨c, hcmem, rfl⟩⟩
  obtain ⟨trial, htest⟩ := digitCheck_sound hslice hmem
  change (match cyclicLookupKey p trial w with
    | none => false
    | some key => tree.contains key ||
        fourGateTemplates.any fun x => canonicalCyclicKey p x == some key) = true at htest
  cases hkey : cyclicLookupKey p trial w with
  | none => simp [hkey] at htest
  | some key =>
    rw [hkey] at htest
    rcases Bool.or_eq_true_iff.mp htest with hgood | hbad
    · left
      apply cyclicCoverage_of_lookupKey hk₀
      rw [hdec]
      exact cyclicCoverage_of_lookupKey hkey (cyclicCoverage_of_shardTree tree hcheck hgood)
    · obtain ⟨x, hx, hmatch⟩ := List.any_eq_true.mp hbad
      have hmatch' : canonicalCyclicKey p x = some key := by simpa using hmatch
      refine Or.inr ⟨x, hx, ?_⟩
      have horbit := key_orbit hk₀
      rw [hdec] at horbit
      obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp (List.min?_mem hmatch')
      exact horbit.trans ((key_orbit hkey).trans (key_orbit hj).symm)

end Research
