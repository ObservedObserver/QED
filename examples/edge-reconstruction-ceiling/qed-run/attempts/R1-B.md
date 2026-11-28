# R1-B — small-case tests and basic verified lemmas

Scope: brute-force tests of edge-reconstructibility for small graphs, and reusable Lean lemmas
about `EdgeHypomorphic` / `EdgeReconstructible` (file `lean/Research/Basics.lean`, imports
`Research.Defs` and `Mathlib.Data.Fintype.Perm`). **The target theorem is not proved and no
step of a proof strategy for it was established.** See "NOT done" at the end.

## 1. Falsification runs (`qed falsify`, logs in `falsify/`)

| log | label | verdict |
|---|---|---|
| `001-every-graph-n-4-edge-reconstructible-n-6.json` | every graph n>=4 edge-reconstructible (n<=6 brute force) | **COUNTEREXAMPLE_FOUND**, 208 iso classes checked |
| `002-n-4-and-m-4-edges-implies-edge-reconstru.json` | n>=4 and m>=4 edges implies edge-reconstructible (n<=6 brute force) | NO_COUNTEREXAMPLE, 208 classes |
| `003-target-hypothesis-m-1000n-unsatisfiable-.json` | C(n,2) < 1000n for 1<=n<=2000 | NO_COUNTEREXAMPLE, 2001 cases |
| `004-no-graph-with-4-n-2000-meets-m-1000n-max.json` | no graph with 4<=n<=2000 meets m>=1000n | NO_COUNTEREXAMPLE, 1997 cases |
| `005-k-n-meets-m-1000n-from-n-2001.json` | K_n meets m>=1000n for n=2001..2003 | NO_COUNTEREXAMPLE, 3 cases |

Script: `falsify/edge_recon_small.py` (and `_m4` variant). Method: enumerate all labelled
graphs on n <= 6 vertices, exact canonical form = minimum edge-bitmask over all n! vertex
permutations, edge-deck = sorted multiset of canonical forms of G - e; two iso classes with the
same (m, deck) are a failure of edge-reconstructibility.

Raw output of run 001:

```
falsify: COUNTEREXAMPLE_FOUND  (0.43s, 208 cases checked)
  counterexample: {'n': 4, 'm': 2, 'graphs': [[[0, 1], [0, 2]], [[0, 3], [1, 2]]]}
  counterexample: {'n': 4, 'm': 3, 'graphs': [[[0, 1], [0, 2], [0, 3]], [[0, 1], [0, 2], [1, 2]]]}
  counterexample: {'n': 5, 'm': 2, 'graphs': [[[0, 1], [0, 2]], [[0, 3], [1, 2]]]}
  counterexample: {'n': 5, 'm': 3, 'graphs': [[[0, 1], [0, 2], [0, 3]], [[0, 1], [0, 2], [1, 2]]]}
  counterexample: {'n': 6, 'm': 2, 'graphs': [[[0, 1], [0, 2]], [[0, 3], [1, 2]]]}
  counterexample: {'n': 6, 'm': 3, 'graphs': [[[0, 1], [0, 2], [0, 3]], [[0, 1], [0, 2], [1, 2]]]}
n: (iso classes, classes that are NOT edge-reconstructible): {1: (1, 0), 2: (2, 0), 3: (4, 0), 4: (11, 4), 5: (34, 4), 6: (156, 4)}
max edge count among non-reconstructible graphs, n>=4: 3
```

What this says:

- For every n in {4,5,6} exactly four iso classes are not edge-reconstructible: the pairs
  {P_3 + isolated, 2K_2 + isolated} (m = 2) and {K_{1,3} + isolated, K_3 + isolated} (m = 3).
  So the hypothesis `n >= 4` does **not** remove the classical counterexamples (contrary to
  remark 4 of `attempts/R0-formalize.md`, which calls them "n <= 3"; with the problem's
  same-vertex-count convention there is no failure at n <= 3 and the failures start at n = 4).
  Only the density hypothesis excludes them.
- Run 002: on n <= 6 no failure has m >= 4. This is evidence only, and says nothing about the
  target range.
- Runs 003–005: the target's hypotheses are unsatisfiable for n <= 2000 and satisfiable from
  n = 2001 (K_2001 has 2001000 = 1000*2001 edges). **Brute force cannot reach the non-vacuous
  range of the target at all**; the small-case evidence above is about neighbouring claims only.

Excluded claim recorded:

```
ledger: excluded "Every graph on n >= 4 vertices is edge-reconstructible (density hypothesis dropped): false, e.g. K_{1,3} vs K_3+K_1 and 2K_2 vs P_3+K_1 on 4 vertices, also with extra isolated vertices" (falsify/001-every-graph-n-4-edge-reconstructible-n-6.json)
```

## 2. Lean lemmas (`lean/Research/Basics.lean`, all in namespace `Research`)

No `sorry`; `lake build` of the whole project succeeds (only warning: the pre-existing `sorry`
in `Research/Main.lean`). Mathlib names confirmed with `qed search --check`:
`SimpleGraph.Iso.mapEdgeSet`, `SimpleGraph.deleteEdges_adj`, `SimpleGraph.Iso.map_adj_iff`,
`Nat.card_congr`, `Nat.card_coe_set_eq`, `SimpleGraph.edgeSet_deleteEdges`,
`Set.ncard_sdiff_singleton_add_one`, `Sym2.map.injective`, `SimpleGraph.edgeSet_eq_empty`,
`SimpleGraph.card_edgeFinset_le_card_choose_two`, `Set.ncard_eq_toFinset_card'`,
`Nat.card_eq_fintype_card`, `Nat.choose_two_right`, `Set.ncard_eq_zero`,
`SimpleGraph.Iso.refl/symm/comp`. (Checked but not usable: `Finite.card_eq`,
`Finite.equivFinOfCardEq` exist but live in `Mathlib.SetTheory.Cardinal.NatCard`, which is not
in the import closure used; `Set.Nat.card_coe_set_eq`, `Equiv.Set.ofEq`,
`Nat.card_eq_iff_nonempty_equiv`, `Finite.equivOfCardEq` DO NOT EXIST.)

| name | statement (informal) |
|---|---|
| `ncard_edgeSet_eq_of_iso` | `G ≃g H → G.edgeSet.ncard = H.edgeSet.ncard` |
| `isoDeleteEdge` (def) | `f : G ≃g H` gives `G.deleteEdges {e} ≃g H.deleteEdges {Sym2.map f e}` |
| `ncard_edgeSet_deleteEdges_singleton` | finite V, `e ∈ G.edgeSet`: `(G − e).edgeSet.ncard + 1 = G.edgeSet.ncard` |
| `EdgeHypomorphic.of_iso` / `.refl` / `.symm` / `.trans` | iso ⇒ hypomorphic; equivalence-relation laws |
| `EdgeHypomorphic.ncard_edgeSet_eq` | hypomorphic graphs have equally many edges |
| `EdgeHypomorphic.card_eq` | projection of the vertex-count conjunct (trivial; not added to ledger) |
| `EdgeReconstructible.of_iso` | edge-reconstructibility is iso-invariant |
| `edgeReconstructible_bot` | the edgeless graph on a finite type is edge-reconstructible |
| `ncard_edgeSet_le_choose_two` | finite V: `G.edgeSet.ncard ≤ (Nat.card V).choose 2` |
| `card_ge_of_dense` | `1 ≤ n`, `1000 * n ≤ m` ⇒ `2001 ≤ n` |
| `claw`, `triK1`, `clawSwap` (defs) | K_{1,3} and K_3+K_1 on `Fin 4`; edge bijection swapping {0,3} and {1,2} |
| `claw_edgeHypomorphic_triK1` | `EdgeHypomorphic claw triK1` (finite checks by `decide`, not `native_decide`) |
| `claw_not_iso_triK1` | `¬ Nonempty (claw ≃g triK1)` |
| `claw_not_edgeReconstructible` | `¬ EdgeReconstructible claw` |
| `not_forall_edgeReconstructible_of_four_le` | `¬ ∀ (V : Type) [Finite V] (G : SimpleGraph V), 4 ≤ Nat.card V → EdgeReconstructible G` |

The last four are a machine-checked version of the excluded claim, and also a sanity check of
the definitions in `Defs.lean`: they do distinguish hypomorphic non-isomorphic graphs.

## 3. `qed ledger add` output

15 theorems added, each audited individually (all report only the standard axioms):

```
ledger += Research.EdgeHypomorphic.symm  [Classical.choice, Quot.sound, propext]
ledger += Research.ncard_edgeSet_eq_of_iso  [Classical.choice, Quot.sound, propext]
ledger += Research.ncard_edgeSet_deleteEdges_singleton  [Classical.choice, Quot.sound, propext]
ledger += Research.EdgeHypomorphic.of_iso  [Classical.choice, Quot.sound, propext]
ledger += Research.EdgeHypomorphic.refl  [Classical.choice, Quot.sound, propext]
ledger += Research.EdgeHypomorphic.trans  [Classical.choice, Quot.sound, propext]
ledger += Research.EdgeHypomorphic.ncard_edgeSet_eq  [Classical.choice, Quot.sound, propext]
ledger += Research.EdgeReconstructible.of_iso  [Classical.choice, Quot.sound, propext]
ledger += Research.edgeReconstructible_bot  [Classical.choice, Quot.sound, propext]
ledger += Research.ncard_edgeSet_le_choose_two  [Classical.choice, Quot.sound, propext]
ledger += Research.card_ge_of_dense  [Classical.choice, Quot.sound, propext]
ledger += Research.claw_edgeHypomorphic_triK1  [Classical.choice, Quot.sound, propext]
ledger += Research.claw_not_iso_triK1  [Classical.choice, Quot.sound, propext]
ledger += Research.claw_not_edgeReconstructible  [Classical.choice, Quot.sound, propext]
ledger += Research.not_forall_edgeReconstructible_of_four_le  [Classical.choice, Quot.sound, propext]
```

`qed ledger verify` afterwards: `ledger verified`. Full `lake build`: `Build completed successfully (2024 jobs)`, only
warning `Research/Main.lean:10:8: declaration uses sorry` (the untouched target).

Note: `ncard_edgeSet_le_choose_two` duplicates `Research.edgeSet_ncard_le_choose_two` that the
concurrent prover put in `Research/Range.lean` (same statement, independent proofs); one can be dropped later.

## 4. NOT done

- The target `Research.edge_reconstruction_linear_density` is untouched (still `sorry` in
  `Main.lean`). Nothing here is a step of a proof of it; nothing here uses the hypothesis
  `m ≥ 1000 n` except to show it forces `n ≥ 2001`.
- No Kelly-type counting lemma was formalized (e.g. "hypomorphic graphs have the same number of
  copies of every graph with fewer edges", degree-sequence reconstruction, or the
  Lovász/Müller/Nash-Williams counting argument). Only edge-count equality is proved.
- The Lovász (m > n(n−1)/4) and Müller (m > n log₂ n) theorems were neither formalized nor
  tested beyond the trivial observation that the n ≤ 6 brute force is consistent with them.
- "m ≥ 4 ⇒ edge-reconstructible" is supported only by brute force on n ≤ 6 (run 002); n = 7
  was not run. It is the open edge reconstruction conjecture in general and is not claimed.
- No evidence of any kind was obtained in the non-vacuous range n ≥ 2001 of the target.
- The 2K_2 / P_3+K_1 counterexample pair was found by brute force only; it is not formalized
  in Lean (only the claw pair is).
