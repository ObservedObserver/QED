# R0 — formalization of the target statement (statement only)

Status: statement typechecks; proof is `sorry` (not attempted). `lake build` succeeds with the
single `declaration uses sorry` warning (plus the harmless non-module import warnings).
Not locked. Files: `lean/Research/Defs.lean`, `lean/Research/Main.lean`, `lean/Research.lean`
(template `Research/Basic.lean` removed).

## Lean statement

```lean
universe u
namespace Research

def EdgeHypomorphic {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nat.card V = Nat.card W ∧
    ∃ φ : G.edgeSet ≃ H.edgeSet,
      ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((φ e : H.edgeSet) : Sym2 W)})

def EdgeReconstructible {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W), EdgeHypomorphic G H → Nonempty (G ≃g H)

theorem edge_reconstruction_linear_density {V : Type u} [Finite V] (G : SimpleGraph V)
    (hn : 4 ≤ Nat.card V) (hm : 1000 * Nat.card V ≤ G.edgeSet.ncard) :
    EdgeReconstructible G
```

Mathlib names confirmed with `qed search --check`: `SimpleGraph.deleteEdges`,
`SimpleGraph.edgeSet`, `SimpleGraph.Iso` (`≃g`), `Nat.card`, `Set.ncard`, `Sym2`.

## Clause-by-clause justification

| Problem text | Lean | Why it matches |
|---|---|---|
| "All graphs are finite and simple" | `G : SimpleGraph V`, `[Finite V]`; `H : SimpleGraph W`, `[Finite W]` | `SimpleGraph` = symmetric irreflexive adjacency (no loops, no multi-edges). Finiteness is of the vertex type. |
| "G − e: same vertex set with e deleted" | `G.deleteEdges {e}` | `deleteEdges : SimpleGraph V → Set (Sym2 V) → SimpleGraph V`; same `V`, adjacency `G.Adj a b ∧ s(a,b) ∉ {e}`. |
| "G, H with the same number of vertices" | `Nat.card V = Nat.card W` | Both types finite, so `Nat.card` is the true cardinality. H lives on its own type `W`, not forced onto `V`. |
| "same edge-deck, i.e. a bijection φ : E(G) → E(H) with G − e ≅ H − φ(e) for every e ∈ E(G)" | `∃ φ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet, Nonempty (G.deleteEdges {↑e} ≃g H.deleteEdges {↑(φ e)})` | The problem's own "i.e." reformulation is used verbatim; an `Equiv` between the edge subtypes is exactly a bijection; equality of multisets of iso classes is equivalent to existence of such a class-preserving bijection. |
| "≅" (isomorphic) | `Nonempty (A ≃g B)` | `≃g` = bijection of vertices with `Adj (f a) (f b) ↔ Adj a b`. The standard notion; unlabelled. |
| "edge-reconstructible: every graph edge-hypomorphic to G is isomorphic to G" | `∀ W [Finite W] H, EdgeHypomorphic G H → Nonempty (G ≃g H)` | Universal over all finite simple graphs H. |
| "n ≥ 4 vertices" | `hn : 4 ≤ Nat.card V` | n = number of vertices. |
| "m ≥ 1000·n edges" | `hm : 1000 * Nat.card V ≤ G.edgeSet.ncard` | `edgeSet` is finite since `V` is, so `ncard` is the true edge count; all in ℕ, no subtraction/division. |

## Modelling decisions a reviewer should scrutinize

1. **Universe of `W`.** `H` ranges over types in the *same* universe `u` as `V`. No loss: any
   finite graph is isomorphic to one on `Fin k` lifted to `Type u` (`ULift`), and all notions
   used are iso-invariant. A fully universe-polymorphic `W : Type v` is impossible inside a `def`
   body returning `Prop` without extra universe parameters; an alternative is `G H : SimpleGraph (Fin n)`.
2. **`Nat.card` / `Set.ncard` junk values.** Both return 0 on infinite types/sets. Harmless here
   only because `[Finite V]` and `[Finite W]` are present; do not drop either instance.
   (`[Finite W]` is in `EdgeReconstructible`, not in `EdgeHypomorphic`; the latter used alone
   with infinite types would be meaningless.)
3. **The vertex-count conjunct is redundant when m ≥ 1** (an iso `G − e ≃g H − φ e` already
   gives a bijection `V ≃ W`), but it is kept because the problem states it and it matters for
   edgeless G (where it is what distinguishes e.g. K̄₂ from K̄₃).
4. **`n ≥ 4` is redundant under the density hypothesis**: m ≤ n(n−1)/2 and m ≥ 1000n force
   n ≥ 2001. So the statement is vacuous for n ≤ 2000 and the classical small counterexamples
   (n ≤ 3) are irrelevant. Kept because the problem states it.
5. **No `Fintype`/`DecidableEq`/`DecidableRel` hypotheses** — `Finite`, `Nat.card`, `ncard`
   were chosen so the statement carries no instance arguments that a proof could exploit or
   that could mismatch.
6. **Edge as `Sym2 V` element, deletion of the singleton set** — `deleteEdges {e}` removes
   exactly one edge since `e ∈ G.edgeSet`.

## Note for the orchestrator (not part of the formalization)

Known results: Lovász (m > n(n−1)/4) and Müller (m > n·log₂ n). The claim m ≥ 1000·n is covered
by Müller only for n < 2^1000; for larger n it is, to my knowledge, beyond the published
literature (edge reconstruction for linear density is open), and I could not verify the cited
source. Budget accordingly: a complete proof may not be attainable, and partial results
(e.g. the Müller range n < 2^1000, or Lovász/Müller themselves) may be the honest deliverable.
