# Problem

<!-- Written once by `qed init`. Do not edit after the target statement is locked. -->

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

## Formal target

Locked with `qed lock` after independent review (`verdicts/R0-formalize.md`: accept). Definitions: `lean/Research/Defs.lean`.

- Theorem: `Research.kite_mixing`
  - Fingerprint: `sha256:a56cb50095682ffc41138d5c3c292d3cc49a6a31b02bdc1628d74b9e483cf98a`

```lean
∀ {ι : Type u_1} {κ : Type u_2} [inst : Fintype ι] [inst_1 : Nonempty ι] [inst_2 : Fintype κ] [inst_3 : Nonempty κ]
  (R C : ι → κ → ℝ),
  Research.IsPayoffMatrix R →
    Research.IsPayoffMatrix C →
      ∀ (s : ℝ),
        0 < s →
          s < 1 / 2 →
            ∀ (x : ι → ℝ) (y : κ → ℝ),
              Research.IsMixed x →
                Research.IsMixed y →
                  Research.InKite s (Research.f1 R x y) (Research.f2 C x y) → ∃ x' y', Research.IsApproxNash R C s x' y'
```

- Theorem: `Research.welfare_cap`
  - Fingerprint: `sha256:a1966c8be5decb4e474feb736bb200a8ca03780a72dd0b70e4a50a82ea3b3808`

```lean
∀ (r X Y : ℝ), 0 < r → r < 1 / 2 → 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → Research.WelfareHyp r X Y → X + Y < 2 - r / (1 - r)
```

- Theorem: `Research.welfare_cap_sharp`
  - Fingerprint: `sha256:278587c51f052759e5719b013abaf1c07d916cbd669ee14e79e48bf54a3c2837`

```lean
∀ (r : ℝ),
  0 < r →
    r < 1 / 2 →
      ∀ (ε : ℝ), 0 < ε → ∃ X Y, 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧ Research.WelfareHyp r X Y ∧ 2 - r / (1 - r) - ε < X + Y
```

