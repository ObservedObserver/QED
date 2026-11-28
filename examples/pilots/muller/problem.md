# Müller's edge-reconstruction theorem

Source: Lemma 2.2(1) of "Edge Reconstruction for Graphs with Linearly Many Edges"
(classical: Lovász 1972, Müller 1977).

## Setting

All graphs are finite and simple. For a graph G and an edge e ∈ E(G), G − e is the graph
on the same vertex set with e deleted. The *edge-deck* of G is the multiset of isomorphism
classes { [G − e] : e ∈ E(G) }. Two graphs G, H on n vertices are *edge-hypomorphic* if they
have the same edge-deck, i.e. there is a bijection φ : E(G) → E(H) with G − e ≅ H − φ(e) for
every e ∈ E(G). G is *edge-reconstructible* if every graph edge-hypomorphic to G is
isomorphic to G.

## Claim

Let G be a graph on n ≥ 4 vertices with m edges. If 2^m ≥ n^n (equivalently
m ≥ n·log₂ n), then G is edge-reconstructible.

## Task

Prove the claim rigorously and formalize it in Lean 4 with Mathlib (Lean toolchain
`leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`): a faithful formal statement and a
complete proof, with no `sorry` and no additional axioms.
