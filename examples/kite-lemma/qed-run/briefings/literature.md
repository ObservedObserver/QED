# Literature briefing — kite lemma for approximate Nash equilibria

Reviewer pass, 2026-11-28. Sources: `qed lit` (arXiv), `qed search --check` (Lean itself, Mathlib v4.36.0).
No proof is attempted here. "Unverified" = not confirmed by a tool call in this pass.

## 1. Definitions

- Bimatrix game: R, C ∈ [0,1]^{m×n}; mixed strategies x ∈ Δ_m, y ∈ Δ_n (nonnegative, sum 1).
- Regrets (same as problem.md; matches arXiv:2204.11525 §2, verified by `--source --grep`):
  f1(x,y) = max_i (Ry)_i − xᵀRy,  f2(x,y) = max_j (xᵀC)_j − xᵀCy. Both are ≥ 0 (a max dominates
  a weighted average) and, with entries in [0,1], ≤ 1.
- (x,y) is an ε-Nash equilibrium (ε-NE) iff max{f1, f2} ≤ ε (2204.11525 §2; ε = 0 is exact NE).
- s-kite K_s, s ∈ (0,1/2): r1, r2 ≥ 0, (1−s)r1 + s·r2 ≤ s, s·r1 + (1−s)r2 ≤ s. This name and region were
  NOT found in any paper I could retrieve; treat it as terminology of the (unlocated) source paper.
- Elementary facts about K_s (arithmetic only, not from a citation; provers must re-derive):
  vertices (0,0), (s/(1−s),0), (s,s), (0,s/(1−s)); the box [0,s]² ⊂ K_s; K_s allows one regret up to
  s/(1−s) > s provided the other is small.

## 2. Known results (each with the citation actually retrieved)

- Polynomial-time ε-NE history, as stated in the introduction of Deligkas–Fasoulakis–Markakis,
  arXiv:2204.11525 (verified by grep; the older papers themselves were not retrieved, so second-hand):
  ε = 3/4 (Kontogiannis–Panagopoulou–Spirakis), 1/2 and ≈0.382 (Daskalakis–Mehta–Papadimitriou),
  0.364 (Bosse–Byrka–Markakis), 0.3393+δ (Tsaknakis–Spirakis, "TS").
- 1/3+δ: Deligkas, Fasoulakis, Markakis, arXiv:2204.11525. Their output profiles are convex combinations
  such as (1/(1+λ−μ)·w + (λ−μ)/(1+λ−μ)·x*, z) — i.e. one player mixes between two strategies while the
  other stays fixed. This "mix one side" device is the closest published relative of claim (a).
- TS analysis is tight at 0.3393: Chen, Deng, Huang, Li, Li, arXiv:2107.01471.
- ≈0.30954+δ, "breaking the 1/3 barrier", via "strategy mixing": D. Li, H. Li, arXiv:2610.05317
  (abstract only; source not grepped).
- Lower-bound side: ε-NE for some constant ε needs quasi-polynomial time under ETH for PPAD, matching the
  Lipton–Markakis–Mehta algorithm: Rubinstein, arXiv:1606.04550 (abstract).
- Welfare-constrained ε-NE: Deligkas–Fearnley–Savani, arXiv:1608.03574 (abstract) — thematic link to X+Y in (b) only.
- A "1/5 approximation" title exists: Gondauri, arXiv:2609.33471, for a restricted "common-kernel" symmetric
  class. Only the search snippet was seen (abstract fetch hit HTTP 429); relation to the source paper unverified.
- Claims (b), (c): no published statement found. They are real-arithmetic statements about two numbers
  X, Y ∈ [0,1] and r ∈ (0,1/2); nothing game-theoretic is needed to state them.

## 3. Mathlib declarations (all confirmed with `qed search --check`)

Simplex — DEPRECATION WARNINGS printed by the check:
- `stdSimplex 𝕜 ι : Set (ι → 𝕜)` — Mathlib.Analysis.Convex.StdSimplex. **Deprecated**: "Use `Convexity.StdSimplex` instead".
- `convex_stdSimplex` (same module) — **deprecated**, use `Convexity.StdSimplex.instConvexSpace`.
- `single_mem_stdSimplex` (same module) — **deprecated**, use `Convexity.StdSimplex.single`.
- `isCompact_stdSimplex` (same module) — **deprecated**, use `Convexity.StdSimplex.compactSpace`.
- Replacement `Convexity.StdSimplex R X` — Mathlib.Geometry.Convex.ConvexSpace.Defs. It is a *structure*
  extending `weights : X →₀ R` (Finsupp), with `.mk weights (0 ≤ weights) (sum = 1)`; not a `Set (ι → ℝ)`.
  Consequence for statement design: a hand-rolled hypothesis (`∀ i, 0 ≤ x i` and `∑ i, x i = 1`) avoids both
  the deprecation and the Finsupp API. (Design remark, not a verified recommendation.)
- `mem_stdSimplex_iff` does NOT exist.

Matrix / dot product — all in Mathlib.Data.Matrix.Mul unless noted:
- `Matrix.mulVec`, `Matrix.vecMul`, `dotProduct` (root namespace, notation `⬝ᵥ`; `Matrix.dotProduct` does NOT exist).
- `Matrix.dotProduct_mulVec : v ⬝ᵥ A.mulVec w = vecMul v A ⬝ᵥ w`; `Matrix.mulVec_mulVec`, `Matrix.vecMul_mulVec`.
- Linearity: `dotProduct_add`, `add_dotProduct`, `dotProduct_smul`, `smul_dotProduct`, `dotProduct_comm`,
  `Matrix.mulVec_add`, `Matrix.mulVec_smul`, `Matrix.add_vecMul`, `Matrix.smul_vecMul`.
- Pure strategies: `Pi.single` (Mathlib.Algebra.Notation.Pi.Basic), `dotProduct_single`, `single_dotProduct`,
  `Matrix.mulVec_single` (result is `MulOpposite.op x • M.col j`), `Matrix.single_vecMul` (`x • M.row i`).
- Unfolding: `Matrix.mulVec_eq_sum`, `Matrix.vecMul_eq_sum`.
- Order: `dotProduct_le_dotProduct_of_nonneg_left` (Mathlib.LinearAlgebra.Matrix.DotProduct). `Matrix.mulVec_mono` does NOT exist.

Finite maxima:
- `Finset.sup'`, `Finset.le_sup'`, `Finset.sup'_le`, `Finset.sup'_le_iff`, `Finset.le_sup'_iff`, `Finset.sup'_lt_iff`,
  `Finset.exists_mem_eq_sup'` — Mathlib.Data.Finset.Lattice.Fold. `Finset.univ_nonempty` — Mathlib.Data.Finset.BooleanAlgebra.
- `Finset.exists_max_image`, `Finset.max'`, `Finset.le_max'` — Mathlib.Data.Finset.Max; `Finite.exists_max` — Mathlib.Data.Fintype.Lattice.
- `⨆` route: `le_ciSup`, `ciSup_le`, `ciSup_mono` (Mathlib.Order.ConditionallyCompleteLattice.Indexed) need
  `Finite.bddAbove_range` (Mathlib.Data.Fintype.Order).
- Average ≤ max: `Finset.centerMass_le_sup` (Mathlib.Analysis.Convex.Combination): for weights ≥ 0 with positive
  sum, `s.centerMass w f ≤ s.sup' _ f`. Also `Finset.exists_le_of_sum_le`, `Finset.exists_lt_of_sum_lt`
  (Mathlib.Algebra.Order.BigOperators.Group.Finset).

Sums and real inequalities:
- `Finset.sum_le_sum`, `Finset.sum_nonneg`, `Finset.sum_pos` (Mathlib.Algebra.Order.BigOperators.Group.Finset);
  `Finset.mul_sum`, `Finset.sum_mul` (…BigOperators.Ring.Finset); `Finset.sum_add_distrib`, `Finset.sum_congr`,
  `Finset.sum_eq_single` (…Group.Finset.Basic); `Finset.sum_comm` (…Group.Finset.Sigma); `Finset.sum_ite_eq`
  (…Group.Finset.Piecewise); `Finset.smul_sum`, `Finset.sum_smul`; `Fin.sum_univ_two`; `smul_eq_mul`, `Pi.add_apply`, `Pi.smul_apply`.
- `div_le_iff₀`, `lt_div_iff₀` (Mathlib.Algebra.Order.GroupWithZero.Basic). The unsubscripted `div_le_iff`,
  `lt_div_iff` do NOT exist in this Mathlib. `max_lt_iff`, `lt_max_iff`, `le_max_iff`, `max_le_iff`
  (Mathlib.Order.Defs.LinearOrder); `mul_le_mul_of_nonneg_left`; `Convex.add_smul_mem`, `Convex.sum_mem`.
- Tactics (`linarith`, `nlinarith`, `positivity`, `field_simp`, `gcongr`): not constants, so `--check` cannot confirm them — unverified.

## 4. Looked for and not found

- The source paper ("An Exact Polynomial-Time Algorithm for 1/5-Approximate Nash Equilibria in Bimatrix
  Games"): `qed lit` with the phrase "1/5-Approximate Nash Equilibria" and with a longer title phrase returned
  "no results"; a full-title retry hit HTTP 429. No arXiv id known. Its Lemma 2.3 could not be read, so the
  problem.md wording is the only statement available; the 7/4 remark at r = 1/5 is unverified against the paper.
- Any published "kite" region / "kite lemma" for approximate NE: query "kite approximate Nash" → no results.
- Nash equilibria or bimatrix games in Mathlib: local `qed search Nash` returned no matches. Regret, ε-NE and
  the kite must all be defined in the project.
- A ready-made "x in simplex ⇒ x ⬝ᵥ v ≤ max_i v_i" lemma over `stdSimplex`: not found by keyword or Loogle;
  the nearest is `Finset.centerMass_le_sup` (different packaging).
- Not retrieved: the original DMP, BBM, TS, KPS, Lipton–Markakis–Mehta papers (author-name queries returned
  nothing). Lean formalizations of Nash equilibria: query rate-limited (429), so unknown.
