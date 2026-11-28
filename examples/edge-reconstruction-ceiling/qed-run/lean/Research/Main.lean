import Research.Defs

universe u

namespace Research

/-- **Edge reconstruction at linear density** (target claim of `problem.md`): every finite
simple graph on `n ≥ 4` vertices with `m ≥ 1000·n` edges is edge-reconstructible.
Here `n = Nat.card V` and `m = G.edgeSet.ncard`. -/
theorem edge_reconstruction_linear_density {V : Type u} [Finite V] (G : SimpleGraph V)
    (hn : 4 ≤ Nat.card V) (hm : 1000 * Nat.card V ≤ G.edgeSet.ncard) :
    EdgeReconstructible G := by
  sorry

end Research
