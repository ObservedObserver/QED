import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Edge reconstruction at linear density

Formal statement of the claim, plus the parts of it that are actually proved here.

IMPORTANT: the full claim (`EdgeReconstructionLinearDensity`) is NOT proved in this file.
It is stated as a `Prop`-valued definition only.  What is proved:

* `edgeReconstructionLinearDensity_of_le_2000`: the claim restricted to `n ≤ 2000`
  (vacuous: a simple graph on `n` vertices has at most `n(n-1)/2 < 1000 n` edges);
* `linearDensity_iff_large`: the full claim is equivalent to its restriction to `n ≥ 2001`;
* sanity lemmas about the definitions.
-/

namespace Research

open SimpleGraph

variable {V : Type*}

/-- `G` and `H` (on the same vertex set, hence the same number of vertices) are
edge-hypomorphic: there is a bijection `φ : E(G) → E(H)` with `G − e ≅ H − φ(e)`. -/
def EdgeHypomorphic (G H : SimpleGraph V) : Prop :=
  ∃ φ : G.edgeSet ≃ H.edgeSet,
    ∀ e : G.edgeSet, Nonempty (G.deleteEdges {e.1} ≃g H.deleteEdges {(φ e).1})

/-- `G` is edge-reconstructible: every graph edge-hypomorphic to `G` is isomorphic to `G`. -/
def EdgeReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, EdgeHypomorphic G H → Nonempty (G ≃g H)

/-- The claim, for a fixed number of vertices `n`. -/
def ClaimAt (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), 1000 * n ≤ Nat.card G.edgeSet → EdgeReconstructible G

/-- **The claim** (Theorem 1.1 of the source): every graph on `n ≥ 4` vertices with
`m ≥ 1000 n` edges is edge-reconstructible.  STATED ONLY, NOT PROVED HERE. -/
def EdgeReconstructionLinearDensity : Prop :=
  ∀ n : ℕ, 4 ≤ n → ClaimAt n

/-! ### Sanity lemmas -/

theorem EdgeHypomorphic.refl (G : SimpleGraph V) : EdgeHypomorphic G G :=
  ⟨Equiv.refl _, fun _ => ⟨Iso.refl⟩⟩

theorem EdgeHypomorphic.card_edgeSet_eq {G H : SimpleGraph V} (h : EdgeHypomorphic G H) :
    Nat.card G.edgeSet = Nat.card H.edgeSet := by
  obtain ⟨φ, -⟩ := h
  exact Nat.card_congr φ

/-- A simple graph on `n` vertices has at most `n (n - 1) / 2` edges. -/
theorem card_edgeSet_le (n : ℕ) (G : SimpleGraph (Fin n)) :
    Nat.card G.edgeSet ≤ n * (n - 1) / 2 := by
  classical
  have h := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin, Nat.choose_two_right, edgeFinset_card] at h
  rwa [Nat.card_eq_fintype_card]

/-- No graph on `n ≤ 2000` vertices (`n ≥ 1`) has `≥ 1000 n` edges. -/
theorem not_dense_of_le_2000 {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2000) (G : SimpleGraph (Fin n)) :
    ¬ 1000 * n ≤ Nat.card G.edgeSet := by
  intro h
  have h3 := (card_edgeSet_le n G)
  have h4 : n * (n - 1) / 2 * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ _
  have h5 : n * (n - 1) ≤ n * 1999 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The claim holds (vacuously) for every `1 ≤ n ≤ 2000`. -/
theorem claimAt_of_le_2000 {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2000) : ClaimAt n :=
  fun G hG => absurd hG (not_dense_of_le_2000 h1 h2 G)

/-- The claim restricted to `4 ≤ n ≤ 2000` (vacuously true). -/
theorem edgeReconstructionLinearDensity_of_le_2000 :
    ∀ n : ℕ, 4 ≤ n → n ≤ 2000 → ClaimAt n :=
  fun _ h4 h => claimAt_of_le_2000 (by omega) h

/-- The full claim is equivalent to its restriction to `n ≥ 2001`. -/
theorem linearDensity_iff_large :
    EdgeReconstructionLinearDensity ↔ ∀ n : ℕ, 2001 ≤ n → ClaimAt n := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n hn
    by_cases h' : n ≤ 2000
    · exact claimAt_of_le_2000 (by omega) h'
    · exact h n (by omega)

end Research

#print axioms Research.linearDensity_iff_large
#print axioms Research.edgeReconstructionLinearDensity_of_le_2000
