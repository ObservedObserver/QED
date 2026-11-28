import Research.Defs
import Mathlib.Tactic

/-!
# The locked target on an explicit range of vertex counts

A simple graph on `n` vertices has at most `n.choose 2 = n(n-1)/2` edges, so the density
hypothesis `1000 * n ≤ m` forces `n ≥ 2001`. Hence the target statement holds (vacuously)
for every vertex count `n ≤ 2000`.
-/

universe u

namespace Research

/-- A finite simple graph on `n` vertices has at most `n.choose 2` edges
(`Finite`/`Nat.card`/`Set.ncard` form). -/
theorem edgeSet_ncard_le_choose_two {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Nat.card V).choose 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h := G.card_edgeFinset_le_card_choose_two
  rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
  exact h

/-- The density hypothesis `1000 * n ≤ m` on a nonempty vertex set forces `n ≥ 2001`. -/
theorem card_ge_2001_of_dense {V : Type u} [Finite V] (G : SimpleGraph V)
    (hn : 1 ≤ Nat.card V) (hm : 1000 * Nat.card V ≤ G.edgeSet.ncard) :
    2001 ≤ Nat.card V := by
  have h := edgeSet_ncard_le_choose_two G
  rw [Nat.choose_two_right] at h
  by_contra hlt
  have hle : Nat.card V - 1 ≤ 1999 := by omega
  have hmul : Nat.card V * (Nat.card V - 1) ≤ Nat.card V * 1999 :=
    Nat.mul_le_mul_left _ hle
  generalize Nat.card V * (Nat.card V - 1) = p at h hmul
  omega

/-- The target statement of `Research.edge_reconstruction_linear_density`, with the extra
hypothesis `Nat.card V ≤ 2000`: on this range the hypotheses are contradictory. -/
theorem edge_reconstruction_linear_density_of_card_le_2000 {V : Type u} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V ≤ 2000)
    (hn : 4 ≤ Nat.card V) (hm : 1000 * Nat.card V ≤ G.edgeSet.ncard) :
    EdgeReconstructible G := by
  have := card_ge_2001_of_dense G (by omega) hm
  omega

/-- A graph with at least `n.choose 2` edges on `n` vertices is the complete graph. -/
theorem eq_top_of_choose_two_le_ncard {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : (Nat.card V).choose 2 ≤ G.edgeSet.ncard) : G = ⊤ := by
  have hsub : G.edgeSet ⊆ (⊤ : SimpleGraph V).edgeSet :=
    SimpleGraph.edgeSet_subset_edgeSet.mpr le_top
  have hle : (⊤ : SimpleGraph V).edgeSet.ncard ≤ G.edgeSet.ncard :=
    (edgeSet_ncard_le_choose_two ⊤).trans h
  exact SimpleGraph.edgeSet_inj.mp
    (Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _))

/-- Complete graphs (stated as: graphs with at least `n.choose 2` edges) are
edge-reconstructible: an edge-hypomorphic graph has the same numbers of vertices and edges,
so it is complete as well. -/
theorem edgeReconstructible_of_choose_two_le_ncard {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : (Nat.card V).choose 2 ≤ G.edgeSet.ncard) : EdgeReconstructible G := by
  intro W _ H hH
  obtain ⟨hc, φ, -⟩ := hH
  have hm : G.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr φ
  have hG : G = ⊤ := eq_top_of_choose_two_le_ncard G h
  have hH : H = ⊤ := eq_top_of_choose_two_le_ncard H (by rw [← hc, ← hm]; exact h)
  obtain ⟨e⟩ := Finite.card_eq.mp hc
  subst hG hH
  exact ⟨SimpleGraph.Iso.completeGraph e⟩

/-- The target statement of `Research.edge_reconstruction_linear_density`, with the extra
hypothesis `Nat.card V ≤ 2001`. For `n ≤ 2000` the hypotheses are contradictory; for
`n = 2001` they force `G` to be complete (`1000 * 2001 = (2001).choose 2`). -/
theorem edge_reconstruction_linear_density_of_card_le_2001 {V : Type u} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V ≤ 2001)
    (hn : 4 ≤ Nat.card V) (hm : 1000 * Nat.card V ≤ G.edgeSet.ncard) :
    EdgeReconstructible G := by
  have h1 := card_ge_2001_of_dense G (by omega) hm
  have h2 : Nat.card V = 2001 := by omega
  apply edgeReconstructible_of_choose_two_le_ncard
  rw [h2] at hm ⊢
  have : Nat.choose 2001 2 = 1000 * 2001 := by rw [Nat.choose_two_right]
  omega

end Research
