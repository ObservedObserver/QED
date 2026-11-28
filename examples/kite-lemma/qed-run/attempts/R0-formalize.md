# R0 — formalization of the target statements (statements only; proofs are `sorry`)

Files: `lean/Research/Defs.lean` (definitions), `lean/Research/Main.lean` (three theorems),
`lean/Research.lean` (imports both; the template `Research/Basic.lean` is removed).
`lake build`: success, the only warnings are three `declaration uses sorry`. Not locked.

## Definitions (`Research/Defs.lean`, namespace `Research`)

```lean
variable {ι κ : Type*}
def IsPayoffMatrix (A : ι → κ → ℝ) : Prop := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1
def IsMixed {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1
def mulVecAt [Fintype κ] (A : ι → κ → ℝ) (y : κ → ℝ) (i : ι) : ℝ := ∑ j, A i j * y j
def vecMulAt [Fintype ι] (x : ι → ℝ) (A : ι → κ → ℝ) (j : κ) : ℝ := ∑ i, x i * A i j
def bilin [Fintype ι] [Fintype κ] (x : ι → ℝ) (A : ι → κ → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j
noncomputable def f1 [Fintype ι] [Nonempty ι] [Fintype κ] (R : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => mulVecAt R y i) - bilin x R y
noncomputable def f2 [Fintype ι] [Fintype κ] [Nonempty κ] (C : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => vecMulAt x C j) - bilin x C y
def IsApproxNash [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (R C : ι → κ → ℝ) (s : ℝ) (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  IsMixed x ∧ IsMixed y ∧ f1 R x y ≤ s ∧ f2 C x y ≤ s
def InKite (s r1 r2 : ℝ) : Prop :=
  0 ≤ r1 ∧ 0 ≤ r2 ∧ (1 - s) * r1 + s * r2 ≤ s ∧ s * r1 + (1 - s) * r2 ≤ s
def WelfareHyp (r X Y : ℝ) : Prop :=
  r < max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y))
```

## The three statements (`Research/Main.lean`)

```lean
theorem kite_mixing {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (R C : ι → κ → ℝ) (hR : IsPayoffMatrix R) (hC : IsPayoffMatrix C)
    (s : ℝ) (hs0 : 0 < s) (hs : s < 1 / 2)
    (x : ι → ℝ) (y : κ → ℝ) (hx : IsMixed x) (hy : IsMixed y)
    (hK : InKite s (f1 R x y) (f2 C x y)) :
    ∃ (x' : ι → ℝ) (y' : κ → ℝ), IsApproxNash R C s x' y'

theorem welfare_cap (r X Y : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (h : WelfareHyp r X Y) :
    X + Y < 2 - r / (1 - r)

theorem welfare_cap_sharp (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ X Y : ℝ, 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧ WelfareHyp r X Y ∧
      2 - r / (1 - r) - ε < X + Y
```

## Index types: arbitrary `Fintype` + `Nonempty` (not `Fin m`, `Fin n`)

- Every `Fin m` with `m ≥ 1` is a `Fintype` with `Nonempty` (`Fin (k+1)`, or via `NeZero m`),
  so the general statement specializes to the problem's m×n matrices with no transport.
  Conversely any finite nonempty type is equivalent to some `Fin m`, `m ≥ 1`, and all
  definitions are sums / maxima over `Finset.univ`, hence invariant under reindexing; the two
  formulations are equivalent in content, the type-class one is not weaker.
- It avoids hypotheses `0 < m` threaded by hand and any ℕ arithmetic/casts in the statement.
- `Nonempty` is exactly "m, n ≥ 1" and is needed even to *state* f1, f2 (`Finset.sup'` takes a
  nonemptiness proof — a maximum over an empty set does not exist in ℝ). Empty index types
  are therefore excluded by the types, as in the problem; they are also vacuous (no
  probability vector on an empty type: the empty sum is 0 ≠ 1).

## (a) `kite_mixing`, clause by clause

| Problem text | Lean | Notes |
|---|---|---|
| real m×n matrices R, C, m, n ≥ 1 | `R C : ι → κ → ℝ`, `[Fintype]`, `[Nonempty]` on both | same shape for R and C enforced by the types |
| all entries in [0, 1] | `hR hC : IsPayoffMatrix _` = `∀ i j, 0 ≤ A i j ∧ A i j ≤ 1` | closed interval; kept as hypotheses for fidelity even if a proof does not need them (dropping them would only strengthen the theorem) |
| s ∈ (0, 1/2) | `0 < s`, `s < 1 / 2` | open at both ends; `1 / 2` is real division, = 0.5 |
| a profile (x, y), x ∈ Δ_m, y ∈ Δ_n | `hx : IsMixed x`, `hy : IsMixed y` | nonneg entries, `∑ = 1` over the whole type |
| (R y)_i, (xᵀ C)_j, xᵀ R y, xᵀ C y | `mulVecAt R y i`, `vecMulAt x C j`, `bilin x R y`, `bilin x C y` | explicit sums; f1 uses R only, f2 uses C only |
| max_i, max_j | `Finset.univ.sup' Finset.univ_nonempty _` | true maximum over *all* pure strategies (ℝ is a linear order, finite nonempty set, so sup' is attained). Sanity-checked in a scratch file: `f1 R x y ≤ s ↔ ∀ i, mulVecAt R y i - bilin x R y ≤ s` by `simp [f1]`; a 1×1 game has `f1 = 0` |
| (f1, f2) ∈ K_s | `InKite s (f1 R x y) (f2 C x y)` | four conjuncts in the problem's order: r1 ≥ 0, r2 ≥ 0, (1−s)r1 + s r2 ≤ s, s r1 + (1−s)r2 ≤ s; all non-strict. Argument order `InKite s r1 r2`: r1 = f1 (row), r2 = f2 (column) |
| the game has an s-approximate NE (x′, y′) | `∃ x' y', IsApproxNash R C s x' y'` | same game (same R, C, same s); `IsApproxNash` *includes* `IsMixed x' ∧ IsMixed y'` so the witness must be a genuine profile, then `f1 ≤ s ∧ f2 ≤ s` (non-strict) |

Points to scrutinize:
1. `IsApproxNash` bundles the simplex conditions. Without them the conclusion would be
   near-trivial junk (arbitrary real vectors), so they must be there; bundling keeps the
   theorem's conclusion a single readable predicate.
2. `InKite` does not carry `s ∈ (0, 1/2)`; that is a theorem hypothesis. `r1, r2 ≥ 0` is
   kept in `InKite` although regrets of mixed profiles are automatically ≥ 0 (redundant but
   literal).
3. The hypothesis profile (x, y) is required to be mixed (`hx`, `hy`), as "a profile" in
   the Setting means x ∈ Δ_m, y ∈ Δ_n.
4. The regrets are *defined* for arbitrary real vectors x, y (total functions); only the
   theorem restricts to mixed ones. No junk-value issue arises: no division, no ℕ subtraction.
5. Bilinear form written as `∑ i, ∑ j, x i * A i j * y j` (parsed `(x i * A i j) * y j`);
   equals both `∑ i, x i * (A y)_i` and `∑ j, (xᵀA)_j * y j` by finite-sum algebra.

## (b) `welfare_cap`

| Problem text | Lean | Notes |
|---|---|---|
| r ∈ (0, 1/2) | `0 < r`, `r < 1 / 2` | open interval |
| X, Y ∈ [0, 1] | `0 ≤ X`, `X ≤ 1`, `0 ≤ Y`, `Y ≤ 1` | closed interval, reals |
| max{(1−r)(1−X) + r(1−Y), r(1−X) + (1−r)(1−Y)} > r | `WelfareHyp r X Y` = `r < max (…) (…)` | binary `max` on ℝ; strict; the two arguments in the problem's order (symmetric anyway) |
| X + Y < 2 − r/(1−r) | `X + Y < 2 - r / (1 - r)` | strict; real division; `1 - r > 1/2 > 0` under the hypotheses so no division-by-zero junk |

Sanity (scratch, `norm_num`): at r = 1/5 the bound is 7/4; `WelfareHyp (1/5) 1 (7/10)` holds
and `¬ WelfareHyp (1/5) 1 (3/4)` (boundary point X + Y = 7/4 is excluded, consistent with strict `<`).

## (c) `welfare_cap_sharp`

| Problem text | Lean | Notes |
|---|---|---|
| for every r ∈ (0, 1/2) and every ε > 0 | `(r : ℝ) (0 < r) (r < 1 / 2) (ε : ℝ) (0 < ε)` | universal, ε after r (order immaterial for ∀∀) |
| there are X, Y ∈ [0, 1] | `∃ X Y : ℝ, 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧ …` | witnesses may depend on r and ε |
| satisfying the hypothesis of (b) | `WelfareHyp r X Y` | literally the same predicate, same r, as in `welfare_cap` — this is why it is a named definition |
| X + Y > 2 − r/(1−r) − ε | `2 - r / (1 - r) - ε < X + Y` | strict, parsed `(2 - r/(1-r)) - ε` |

Together (b) and (c) say sup{X + Y} over the admissible set equals 2 − r/(1−r) and is not
attained, which is the intended meaning of "the constant cannot be improved".

## Other modelling / engineering decisions for the reviewer

- Number type ℝ throughout (problem says real matrices; (b), (c) over ℝ). No ℕ/ℤ arithmetic.
- No Mathlib `Matrix`, `stdSimplex`, `dotProduct`: explicit sums were preferred for
  at-a-glance checking. Equivalence with `Matrix.mulVec`/`stdSimplex ℝ ι` is definitional
  up to unfolding/commutativity but is not stated.
- Module system: this Mathlib is built with Lean's module system and warns on every import
  from a non-`module` file. To keep the build output to the three `sorry` warnings the files
  start with `module`, use `public import`, and `Defs.lean` is under `@[expose] public section`
  (definitions unfold for downstream files), `Main.lean` under `public section`. Checked:
  a plain non-module file importing `Research` sees and unfolds everything, and `qed audit`
  runs on the project (currently failing only on the three `sorry`s, as expected).
  Provers adding files should follow the same header pattern.
- `Mathlib.Data.Real.Basic` is deprecated in this Mathlib (moved to
  `Mathlib.Basic.Real.Basic`, which is what `Defs.lean` imports). Other imports:
  `Mathlib.Data.Fintype.Basic`, `Mathlib.Data.Finset.Lattice.Fold`,
  `Mathlib.Algebra.BigOperators.Group.Finset.Basic` — all cached.
- Names confirmed with `qed search --check`: `Finset.sup'`, `Finset.univ_nonempty`,
  `Finset.sum`, `Finset.univ`, `Fintype`, `Nonempty`, `Max.max` (the `max` used in `WelfareHyp`).
- Universe polymorphic index types (`Type*`); instances `Fintype`/`Nonempty` are part of
  the statement and will be part of the lock. No `DecidableEq` is assumed in the statements
  (a proof needing it can use `classical`).
