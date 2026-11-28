import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Edge reconstruction: definitions

Definitions needed to state "every graph on `n ≥ 4` vertices with `m ≥ 1000·n` edges is
edge-reconstructible" (see `.math-research/problem.md`). A graph is a Mathlib
`SimpleGraph V` (symmetric irreflexive adjacency relation on `V`), "finite" is `[Finite V]`,
and an isomorphism `G ≅ H` is `G ≃g H` (a bijection of vertex types preserving adjacency in
both directions).
-/

universe u

namespace Research

/-- Problem text: "Two graphs G, H with the same number of vertices are *edge-hypomorphic* if
they have the same edge-deck, i.e. there is a bijection φ : E(G) → E(H) with
G − e ≅ H − φ(e) for every e ∈ E(G)."

* `Nat.card V = Nat.card W` is "the same number of vertices";
* `φ : G.edgeSet ≃ H.edgeSet` is the bijection `E(G) → E(H)`;
* `G.deleteEdges {e}` is `G − e` (same vertex type, the single edge `e` removed);
* `Nonempty (_ ≃g _)` is "is isomorphic to". -/
def EdgeHypomorphic {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nat.card V = Nat.card W ∧
    ∃ φ : G.edgeSet ≃ H.edgeSet,
      ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((φ e : H.edgeSet) : Sym2 W)})

/-- Problem text: "G is *edge-reconstructible* if every graph edge-hypomorphic to G is
isomorphic to G." Here "every graph" ranges over all finite simple graphs `H` on an arbitrary
finite vertex type `W` (in the same universe as `V`). -/
def EdgeReconstructible {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W), EdgeHypomorphic G H → Nonempty (G ≃g H)

end Research
