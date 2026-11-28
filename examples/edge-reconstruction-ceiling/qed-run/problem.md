# Problem

<!-- Written once by `qed init`. Do not edit after the target statement is locked. -->

# Edge reconstruction at linear density

Source: Theorem 1.1 of "Unconditional Edge Reconstruction of Simple Graphs of Linear
Density" (a 47-page proof; no formalization has been released).

## Setting

All graphs are finite and simple. For a graph G and an edge e ∈ E(G), G − e is the graph
on the same vertex set with e deleted. The *edge-deck* of G is the multiset of isomorphism
classes { [G − e] : e ∈ E(G) }. Two graphs G, H with the same number of vertices are
*edge-hypomorphic* if they have the same edge-deck, i.e. there is a bijection
φ : E(G) → E(H) with G − e ≅ H − φ(e) for every e ∈ E(G). G is *edge-reconstructible* if
every graph edge-hypomorphic to G is isomorphic to G.

## Claim

Every graph on n ≥ 4 vertices with m ≥ 1000·n edges is edge-reconstructible.

## Task

Prove the claim rigorously and formalize it in Lean 4 with Mathlib (Lean toolchain
`leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`): a faithful formal statement and a
complete proof, with no `sorry` and no additional axioms.

## Formal target

<!-- Filled in by the orchestrator after `qed lock`: theorem name, Lean statement, fingerprint. -->

- Theorem: _not locked yet_
- Fingerprint: _not locked yet_
