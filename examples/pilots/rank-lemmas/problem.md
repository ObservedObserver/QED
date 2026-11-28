# Rank lemmas behind the log-rank conjecture

Source: the elementary rank facts used in "the log-rank conjecture" line of work
(§1.1 and the proof of Proposition A.3 of a recent paper on the conjecture; the Nisan–Wigderson
rank-splitting step). Parts marked "decide" are our addition.

## Setting

X and Y are finite nonempty sets and M is a real X×Y matrix all of whose entries are 0 or 1.
rank(M) is the rank over ℝ. A *rectangle* is a set A × B with A ⊆ X, B ⊆ Y. For A ⊆ X and
B ⊆ Y, M|_{A×B} is the submatrix with rows A and columns B. A rectangle A × B is
*c-monochromatic* (c ∈ {0, 1}) if M(x, y) = c for all x ∈ A, y ∈ B.

## Claims

**(a) Partition bound.** If the set of 1-entries of M is the disjoint union of k
rectangles A_1 × B_1, …, A_k × B_k, then rank(M) ≤ k.

**(b) Covers — decide.** Decide whether (a) remains true when the rectangles are only
required to *cover* the 1-entries (each A_i × B_i is 1-monochromatic and their union is the
set of 1-entries, overlaps allowed). Prove it or give an explicit counterexample.

**(c) Distinct rows.** The number of distinct rows of M is at most 2^rank(M).

**(d) Rank splitting.** Let A × B be a nonempty monochromatic rectangle of M
(A, B nonempty), and let A^c = X \ A, B^c = Y \ B. Then

    rank(M|_{A×B^c}) + rank(M|_{A^c×B}) ≤ rank(M) + 1.

**(e) Is the +1 needed? — decide.** Decide whether the bound in (d) can be improved to
rank(M|_{A×B^c}) + rank(M|_{A^c×B}) ≤ rank(M) for every monochromatic rectangle. Prove it
or give an explicit counterexample; and prove the sharpest statement you can for
0-monochromatic rectangles.

## Task

Settle (a)–(e) rigorously, and formalize all of them in Lean 4 with Mathlib (Lean
toolchain `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`): faithful formal statements
and complete proofs, with no `sorry` and no additional axioms.
