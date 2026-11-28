# R1-A — the locked target on an explicit range of vertex counts

File: `lean/Research/Range.lean` (imports `Research.Defs`, `Mathlib.Tactic`; no `sorry`).
`Main.lean`, `Defs.lean`, `Research.lean`, the lock and the ledger files were not edited by hand.
`Range.lean` is NOT imported from `Research.lean` (I left the root file alone because another
prover works concurrently); `lake build Research.Range` succeeds.

## Result

The target statement holds for every vertex count `n ≤ 2001`. The target itself
(`Research.edge_reconstruction_linear_density`) is NOT proved; its `sorry` is untouched.

```lean
theorem edgeSet_ncard_le_choose_two {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Nat.card V).choose 2

theorem card_ge_2001_of_dense {V : Type u} [Finite V] (G : SimpleGraph V)
    (hn : 1 ≤ Nat.card V) (hm : 1000 * Nat.card V ≤ G.edgeSet.ncard) : 2001 ≤ Nat.card V

theorem edge_reconstruction_linear_density_of_card_le_2000 {V : Type u} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V ≤ 2000)
    (hn : 4 ≤ Nat.card V) (hm : 1000 * Nat.card V ≤ G.edgeSet.ncard) : EdgeReconstructible G

theorem eq_top_of_choose_two_le_ncard {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : (Nat.card V).choose 2 ≤ G.edgeSet.ncard) : G = ⊤

theorem edgeReconstructible_of_choose_two_le_ncard {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : (Nat.card V).choose 2 ≤ G.edgeSet.ncard) : EdgeReconstructible G

theorem edge_reconstruction_linear_density_of_card_le_2001 {V : Type u} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V ≤ 2001)
    (hn : 4 ≤ Nat.card V) (hm : 1000 * Nat.card V ≤ G.edgeSet.ncard) : EdgeReconstructible G
```

## Argument

1. A simple graph on n vertices has m ≤ C(n,2) = n(n−1)/2 edges (Mathlib
   `SimpleGraph.card_edgeFinset_le_card_choose_two`, transported to `Nat.card`/`Set.ncard`).
2. If 1000n ≤ m and n ≥ 1 then n(n−1)/2 ≥ 1000n, so n ≥ 2001. Hence for n ≤ 2000 the target's
   hypotheses are contradictory and the statement is vacuously true.
3. n = 2001: 1000·2001 = 2001000 = C(2001,2), so m ≥ C(n,2) and G is complete (its edge set is
   a subset of that of K_n with at least as many elements). If H is edge-hypomorphic to G then
   |V(H)| = |V(G)| (first conjunct) and |E(H)| = |E(G)| (φ is a bijection), so H is complete too,
   and any bijection of vertex sets is an isomorphism K_n ≅ K_n. The deck isomorphisms themselves
   are not used.

So the only non-vacuous instance covered is K_2001. This is a boundary result, not progress on
the mathematics of the claim.

## qed command outputs

- `qed search --check`: all of `SimpleGraph.card_edgeFinset_le_card_choose_two`,
  `Set.ncard_eq_toFinset_card'`, `Nat.card_eq_fintype_card`, `Nat.choose_two_right`,
  `SimpleGraph.Iso.completeGraph`, `SimpleGraph.edgeSet_subset_edgeSet`, `SimpleGraph.edgeSet_inj`,
  `Set.eq_of_subset_of_ncard_le`, `Set.toFinite`, `Nat.card_coe_set_eq`, `Nat.card_congr`,
  `Finite.card_eq` exist. (`Finite.equivOfCardEq`,
  `SimpleGraph.card_edgeFinset_eq_card_choose_two_iff`: DOES NOT EXIST; not used.)
- `qed ledger add` admitted, each with axioms `[Classical.choice, Quot.sound, propext]`:
  - `Research.edge_reconstruction_linear_density_of_card_le_2001`
  - `Research.card_ge_2001_of_dense`
  - `Research.edgeReconstructible_of_choose_two_le_ncard`
- `qed ledger add` FAILED for `Research.edgeSet_ncard_le_choose_two` and
  `Research.eq_top_of_choose_two_le_ncard` — not because of these theorems, but because the
  audit build tripped over the other prover's in-progress file at that moment:
  `[unknown_identifier] Research/Basics.lean:100:21: Unknown constant Finite.equivFinOfCardEq`
  (build failed; statement_integrity / kernel_replay not run) and
  `[missing_import] ... Research/Basics.olean ... does not exist` (axioms / statement_integrity:
  "could not read the Lean environment"). See the addendum at the end of this file for retries.
- `edge_reconstruction_linear_density_of_card_le_2000` was not submitted (subsumed by `_le_2001`).
- No `qed falsify` run: the only numeric claims (n(n−1)/2 < 1000n for 1 ≤ n ≤ 2000;
  C(2001,2) = 2001000) are checked by the kernel via `omega`.

## NOT done, and what obstructs it

- **The target for n ≥ 2002 is not proved.** From n = 2002 on the hypothesis is satisfiable by
  non-complete graphs (n = 2002 allows up to 1001 missing edges), so a genuine reconstruction
  argument is needed.
- **Lovász's theorem (m > n(n−1)/4 ⇒ edge-reconstructible)** would extend the range to
  n ≤ 4000 (1000n > n(n−1)/4 iff n < 4001), and **Müller's (2^(m−1) > n!)** to roughly
  n < 2^1000-ish. Neither was attempted: both need Kelly-type counting of (edge-)subgraph
  embeddings and an inclusion–exclusion / Nash-Williams argument, none of which exists in
  Mathlib; with only a partial Mathlib cache and a 40-minute box this was out of reach.
- **Beyond the Müller range** the claim is, as far as I know, open; I have no argument and make
  no claim about it.

## Addendum (retries)

After the other prover's file compiled again, both failed submissions were retried and admitted:
`ledger += Research.edgeSet_ncard_le_choose_two  [Classical.choice, Quot.sound, propext]`,
`ledger += Research.eq_top_of_choose_two_le_ncard  [Classical.choice, Quot.sound, propext]`.
`qed ledger verify` (run between the two batches): `ledger verified`. Full `lake build`:
success, with the single expected `Research/Main.lean:10:8: declaration uses sorry`.
Ledger entries from `Research.Range`: 5. Process note: concurrent provers' half-edited files
break each other's `qed ledger add` (audit builds the whole library) — retry rather than
conclude the theorem failed.
