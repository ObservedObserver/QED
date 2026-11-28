import Research.Defs
import Mathlib.Data.Fintype.Perm

/-!
# Basic facts about edge-hypomorphism (round R1, prover B)

Reusable lemmas about `Research.EdgeHypomorphic` and `Research.EdgeReconstructible`:
isomorphism invariance, reflexivity / symmetry / transitivity, equality of edge counts,
the edge count of `G − e`, the edgeless case, and the fact that the density hypothesis
`1000 * n ≤ m` forces `n ≥ 2001`.
-/

universe u

namespace Research

open SimpleGraph

/-- Isomorphic graphs have the same number of edges. -/
theorem ncard_edgeSet_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr f.mapEdgeSet

/-- An isomorphism `G ≃g H` restricts to an isomorphism `G − e ≃g H − f(e)`. -/
def isoDeleteEdge {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (e : Sym2 V) : G.deleteEdges {e} ≃g H.deleteEdges {Sym2.map f e} where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [deleteEdges_adj, Set.mem_singleton_iff]
    have h1 : H.Adj (f a) (f b) ↔ G.Adj a b := f.map_adj_iff
    have h2 : s(f a, f b) = Sym2.map f e ↔ s(a, b) = e := by
      change Sym2.map f s(a, b) = Sym2.map f e ↔ s(a, b) = e
      exact (Sym2.map.injective f.injective).eq_iff
    exact and_congr h1 (not_congr h2)

/-- Deleting one edge of a finite graph lowers the edge count by exactly one. -/
theorem ncard_edgeSet_deleteEdges_singleton {V : Type*} [Finite V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)

/-- Isomorphic graphs are edge-hypomorphic. -/
theorem EdgeHypomorphic.of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : EdgeHypomorphic G H :=
  ⟨Nat.card_congr f.toEquiv, f.mapEdgeSet, fun e => ⟨isoDeleteEdge f e⟩⟩

/-- Edge-hypomorphism is reflexive. -/
theorem EdgeHypomorphic.refl {V : Type u} (G : SimpleGraph V) : EdgeHypomorphic G G :=
  EdgeHypomorphic.of_iso Iso.refl

/-- Edge-hypomorphism is symmetric. -/
theorem EdgeHypomorphic.symm {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : EdgeHypomorphic G H) : EdgeHypomorphic H G := by
  obtain ⟨hc, φ, hφ⟩ := h
  refine ⟨hc.symm, φ.symm, fun e' => ?_⟩
  have h1 := hφ (φ.symm e')
  rw [Equiv.apply_symm_apply] at h1
  exact h1.map Iso.symm

/-- Edge-hypomorphism is transitive. -/
theorem EdgeHypomorphic.trans {U V W : Type u} {F : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} (h₁ : EdgeHypomorphic F G) (h₂ : EdgeHypomorphic G H) :
    EdgeHypomorphic F H := by
  obtain ⟨hc₁, φ₁, hφ₁⟩ := h₁
  obtain ⟨hc₂, φ₂, hφ₂⟩ := h₂
  refine ⟨hc₁.trans hc₂, φ₁.trans φ₂, fun e => ?_⟩
  obtain ⟨a⟩ := hφ₁ e
  obtain ⟨b⟩ := hφ₂ (φ₁ e)
  exact ⟨b.comp a⟩

/-- Edge-hypomorphic graphs have the same number of edges. -/
theorem EdgeHypomorphic.ncard_edgeSet_eq {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (h : EdgeHypomorphic G H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  obtain ⟨-, φ, -⟩ := h
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr φ

/-- Edge-hypomorphic graphs have the same number of vertices (by definition). -/
theorem EdgeHypomorphic.card_eq {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (h : EdgeHypomorphic G H) : Nat.card V = Nat.card W := h.1

/-- Edge-reconstructibility is invariant under isomorphism. -/
theorem EdgeReconstructible.of_iso {V V' : Type u} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ≃g G') (hG : EdgeReconstructible G) : EdgeReconstructible G' := by
  intro W _ H hH
  obtain ⟨g⟩ := hG W H ((EdgeHypomorphic.of_iso f).trans hH)
  exact ⟨g.comp f.symm⟩

/-- The edgeless graph on a finite vertex type is edge-reconstructible. -/
theorem edgeReconstructible_bot {V : Type u} [Finite V] :
    EdgeReconstructible (⊥ : SimpleGraph V) := by
  intro W _ H hH
  have hm := hH.ncard_edgeSet_eq
  rw [edgeSet_bot, Set.ncard_empty] at hm
  have hE : H.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hm.symm
  have hbot : H = ⊥ := edgeSet_eq_empty.mp hE
  subst hbot
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have hc := hH.card_eq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨σ⟩ := Fintype.card_eq.mp hc
  exact ⟨{ toEquiv := σ, map_rel_iff' := by intro a b; simp }⟩

/-- A finite simple graph on `n` vertices has at most `n choose 2` edges. -/
theorem ncard_edgeSet_le_choose_two {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Nat.card V).choose 2 := by
  classical
  have := Fintype.ofFinite V
  have h := G.card_edgeFinset_le_card_choose_two
  rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
  exact h

/-- The density hypothesis of the target (`1000 * n ≤ m`, together with `n ≥ 1`) can only
hold when `n ≥ 2001`; in particular the target statement is vacuous for `n ≤ 2000`. -/
theorem card_ge_of_dense {V : Type*} [Finite V] (G : SimpleGraph V)
    (hn : 1 ≤ Nat.card V) (hm : 1000 * Nat.card V ≤ G.edgeSet.ncard) :
    2001 ≤ Nat.card V := by
  have h := ncard_edgeSet_le_choose_two G
  rw [Nat.choose_two_right] at h
  by_contra hlt
  have hp : Nat.card V * (Nat.card V - 1) ≤ Nat.card V * 1999 :=
    Nat.mul_le_mul_left _ (by omega)
  generalize Nat.card V * (Nat.card V - 1) = p at h hp
  omega

/-! ## A formal counterexample when the density hypothesis is dropped -/

/-- The claw `K_{1,3}` on `Fin 4` (centre `0`). -/
def claw : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- The triangle on `{0,1,2}` plus the isolated vertex `3`. -/
def triK1 : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a ≠ 3 ∧ b ≠ 3
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel claw.Adj := fun a b => by unfold claw; infer_instance
instance : DecidableRel triK1.Adj := fun a b => by unfold triK1; infer_instance

/-- The edge bijection: swap the edges `{0,3}` and `{1,2}`. -/
def clawSwap : Equiv.Perm (Sym2 (Fin 4)) := Equiv.swap s(0, 3) s(1, 2)

theorem clawSwap_mem : ∀ e : Sym2 (Fin 4), e ∈ claw.edgeSet ↔ clawSwap e ∈ triK1.edgeSet := by
  decide

theorem claw_deck : ∀ e : Sym2 (Fin 4), e ∈ claw.edgeSet →
    ∃ σ : Equiv.Perm (Fin 4), ∀ a b : Fin 4,
      (triK1.deleteEdges {clawSwap e}).Adj (σ a) (σ b) ↔ (claw.deleteEdges {e}).Adj a b := by
  decide

theorem claw_not_iso : ∀ σ : Equiv.Perm (Fin 4), ¬ ∀ a b : Fin 4,
    triK1.Adj (σ a) (σ b) ↔ claw.Adj a b := by
  decide


/-- The claw and triangle-plus-isolated-vertex are edge-hypomorphic. -/
theorem claw_edgeHypomorphic_triK1 : EdgeHypomorphic claw triK1 := by
  refine ⟨rfl, clawSwap.subtypeEquiv clawSwap_mem, fun e => ?_⟩
  obtain ⟨σ, hσ⟩ := claw_deck e e.2
  exact ⟨{ toEquiv := σ, map_rel_iff' := fun {a b} => hσ a b }⟩

/-- The claw is not isomorphic to the triangle plus an isolated vertex. -/
theorem claw_not_iso_triK1 : ¬ Nonempty (claw ≃g triK1) := by
  rintro ⟨f⟩
  exact claw_not_iso f.toEquiv (fun _ _ => f.map_adj_iff)

/-- The claw `K_{1,3}` (4 vertices, 3 edges) is **not** edge-reconstructible. -/
theorem claw_not_edgeReconstructible : ¬ EdgeReconstructible claw := fun h =>
  claw_not_iso_triK1 (h _ _ claw_edgeHypomorphic_triK1)

/-- The target claim with the density hypothesis dropped is false: not every finite graph on
`n ≥ 4` vertices is edge-reconstructible. -/
theorem not_forall_edgeReconstructible_of_four_le :
    ¬ ∀ (V : Type) [Finite V] (G : SimpleGraph V), 4 ≤ Nat.card V → EdgeReconstructible G :=
  fun h => claw_not_edgeReconstructible (h _ claw (by simp))

end Research
