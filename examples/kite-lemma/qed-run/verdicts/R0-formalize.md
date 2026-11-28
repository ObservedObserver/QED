# Verdict R0-formalize: accept

Scope: `lean/Research/Defs.lean`, `lean/Research/Main.lean` (statements only, proofs `sorry`)
against claims (a), (b), (c) of `problem.md`. Checked independently of `attempts/R0-formalize.md`.
`lake build` succeeds (3 `sorry` warnings only). The Lean files were not edited; the scratch file
lived outside the project and has been deleted.

## Objections

None found. No clause of the three statements deviates from `problem.md`.

## What was tried

Elaborated signatures (`#check`) were read back, not just the source text.

(a) `kite_mixing`
1. Quantifiers: `∀ ι κ [Fintype] [Nonempty], ∀ R C, payoff bounds → ∀ s ∈ (0,1/2) → ∀ x y mixed →
   InKite … → ∃ x' y', IsApproxNash R C s x' y'`. Same game and same `s` in hypothesis and
   conclusion; witness may depend on everything. Matches.
2. Hypotheses: entries in [0,1] for both R and C (closed), `0 < s`, `s < 1/2` (open), x, y mixed,
   kite membership. None added, none dropped.
3. `f1`: max over the row index `ι` of `∑_j R i j * y j`, minus `∑_i ∑_j x i * R i j * y j`; uses R
   only. `f2`: max over the column index `κ` of `∑_i x i * C i j`, minus bilinear form with C.
   Proved in scratch: `mulVecAt A y i = Matrix.mulVec (Matrix.of A) y i`,
   `vecMulAt x A j = Matrix.vecMul x (Matrix.of A) j`, `bilin x A y = x ⬝ᵥ (A *ᵥ y)`,
   `bilin x A y = ∑ j, vecMulAt x A j * y j`, `IsMixed p ↔ p ∈ stdSimplex ℝ α`.
4. `Finset.sup'` is a true attained maximum over all pure strategies: proved
   `f1 R x y ≤ s ↔ ∀ i, mulVecAt R y i - bilin x R y ≤ s` (same for `f2`) and
   `∃ i, f1 R x y = mulVecAt R y i - bilin x R y`.
5. Row/column transposition test on a non-square, asymmetric 2×3 game
   (R = [[1,0,0],[0,1,0]], C = [[0,0,1],[0,1/2,0]], y = e₂): with x = e₁, `f1 = 1`, `f2 = 1`;
   with x = e₂, `f1 = 0`, `f2 = 0`. Values agree with hand computation; a transposed or
   index-swapped definition would not typecheck / would give different numbers.
6. `InKite s r1 r2`: four conjuncts, all non-strict, coefficients `(1-s), s` then `s, (1-s)` as in
   the problem; called with `r1 = f1`, `r2 = f2`. Not degenerate: `InKite (1/4) (1/3) 0` holds
   although `1/3 > 1/4`, so the hypothesis profile need not itself be an s-equilibrium and the
   conclusion does not follow by taking `x' = x, y' = y`.
7. Conclusion requires a genuine profile: `IsApproxNash` contains `IsMixed x' ∧ IsMixed y'`;
   proved `¬ IsApproxNash R C s 0 0` for all games, so junk vectors are rejected. Inequalities
   `≤ s` non-strict as in the problem.
8. Edge cases: empty index types are excluded by `[Nonempty]` (= "m, n ≥ 1") and `IsMixed` is
   false on `Empty`; 1×1 game gives `f1 = 0`; hypotheses are jointly satisfiable (explicit 1×1
   instance), so the theorem is not vacuous.
9. "Too easy" attempt: no shortcut through a vacuous or trivially satisfiable definition found.
   (See disclosure 1 for the one sense in which the statement is logically weak; it is the
   informal claim's weakness, not the formalization's.)

(b) `welfare_cap`
10. `∀ r X Y : ℝ`, `0 < r`, `r < 1/2`, `0 ≤ X ≤ 1`, `0 ≤ Y ≤ 1`, `r < max(…)(…)` strict, conclusion
    `X + Y < 2 - r/(1-r)` strict. Real division, denominator > 1/2. Matches.
11. `WelfareHyp` arguments are exactly `(1-r)(1-X) + r(1-Y)` and `r(1-X) + (1-r)(1-Y)`.
    Checked: `WelfareHyp (1/5) 1 (7/10)`; `¬ WelfareHyp (1/5) 1 (3/4)`; `¬ WelfareHyp (1/5) (3/4) 1`;
    `¬ WelfareHyp (1/5) 1 1`; `2 - (1/5)/(1 - 1/5) = 7/4`. Hand proof of (b) confirms the statement
    is true and that the strict hypothesis and `Y ≥ 0`-type bounds are genuinely used
    (consistent with falsify runs 004, 007, 008, 009).

(c) `welfare_cap_sharp`
12. `∀ r ∈ (0,1/2), ∀ ε > 0, ∃ X Y`, both in [0,1] (closed), the *same* predicate `WelfareHyp r X Y`
    as in (b), and `2 - r/(1-r) - ε < X + Y` strict. Order ∀r ∀ε ∃X ∃Y as in the problem. Matches.

General
13. Number type ℝ everywhere; no ℕ subtraction, no truncated division, no casts.
14. `kite_mixing` currently depends on `sorryAx` plus the three standard axioms only; no custom
    axioms or `opaque`/`instance` tricks in either file.

## Faithful, but worth disclosing in a paper

1. Claim (a), as worded in `problem.md` and hence in Lean, is a pure existence statement. Since
   every finite bimatrix game has an exact Nash equilibrium, the conclusion is true without the
   kite hypothesis (falsify run 016 is consistent with this). The Lean theorem therefore does
   not by itself certify the content of the source lemma, namely that an s-equilibrium is
   obtained from (x, y) by an explicit mixing with best responses. A paper should say so, and
   ideally also state and prove the constructive form (explicit x', y' in terms of x, y and
   best responses) as a separate lemma from which `kite_mixing` follows.
2. Index sets are arbitrary `Fintype` + `Nonempty` types in independent universes rather than
   `Fin m`, `Fin n` with m, n ≥ 1 (equivalent up to reindexing, slightly more general).
3. Matrices, strategies, products and the simplex are hand-rolled (`ι → κ → ℝ`, explicit sums,
   `IsMixed`) instead of Mathlib's `Matrix`, `mulVec`, `vecMul`, `stdSimplex`; equivalence was
   checked in scratch but is not part of the project.
4. `f1`, `f2` are total functions on arbitrary real vectors; mixedness is imposed by the theorem
   and by `IsApproxNash`, not by the regret definitions.
5. `InKite` keeps `r1, r2 ≥ 0` literally (redundant for regrets of mixed profiles) and does not
   carry `s ∈ (0,1/2)`, which is a theorem hypothesis.
6. The payoff bounds `hR`, `hC` are kept for fidelity; a proof may not use them (cf. disclosure 1).
