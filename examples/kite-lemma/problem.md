# The kite lemma for approximate Nash equilibria

Source: Lemma 2.3(a) and the welfare-cap step in the proof of Lemma 2.3(b) of "An Exact
Polynomial-Time Algorithm for 1/5-Approximate Nash Equilibria in Bimatrix Games"
(the paper's Lean development has not been released). Part (c) is our addition.

## Setting

A bimatrix game is a pair of real m×n matrices R (row player's payoffs) and C (column
player's payoffs), m, n ≥ 1, with all entries in [0, 1]. A mixed strategy of the row player
is a probability vector x ∈ Δ_m (nonnegative entries summing to 1); of the column player,
y ∈ Δ_n. The *regrets* of a profile (x, y) are

    f1(x, y) = max_i (R y)_i − xᵀ R y        (row player)
    f2(x, y) = max_j (xᵀ C)_j − xᵀ C y        (column player)

and (x, y) is an *s-approximate Nash equilibrium* if f1(x, y) ≤ s and f2(x, y) ≤ s.

For s ∈ (0, 1/2), the *s-kite* is the region

    K_s = { (r1, r2) ∈ ℝ²,  r1, r2 ≥ 0 :  (1 − s)·r1 + s·r2 ≤ s   and   s·r1 + (1 − s)·r2 ≤ s }.

## Claims

**(a) Kite mixing.** Let s ∈ (0, 1/2). If the regret pair (f1(x, y), f2(x, y)) of a profile
(x, y) lies in K_s, then the game has an s-approximate Nash equilibrium (x′, y′).

**(b) Welfare cap.** Let r ∈ (0, 1/2) and X, Y ∈ [0, 1]. If

    max{ (1 − r)(1 − X) + r(1 − Y),  r(1 − X) + (1 − r)(1 − Y) } > r,

then X + Y < 2 − r/(1 − r). (At r = 1/5 this is the bound X + Y < 7/4 used in the paper.)

**(c) Sharpness.** The constant in (b) cannot be improved: for every r ∈ (0, 1/2) and every
ε > 0 there are X, Y ∈ [0, 1] satisfying the hypothesis of (b) with X + Y > 2 − r/(1 − r) − ε.

## Task

Prove (a), (b) and (c) rigorously, and formalize all three in Lean 4 with Mathlib
(Lean toolchain `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`): faithful formal
statements and complete proofs, with no `sorry` and no additional axioms.
