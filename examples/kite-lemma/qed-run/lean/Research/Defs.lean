module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Definitions for the kite lemma (bimatrix games, regrets, approximate Nash equilibria)

Everything is stated with explicit finite sums over arbitrary finite nonempty index types
`ι` (pure strategies of the row player, "m ≥ 1") and `κ` (pure strategies of the column
player, "n ≥ 1"). A payoff matrix is a plain function `ι → κ → ℝ`; a mixed strategy is a
plain function `ι → ℝ` (resp. `κ → ℝ`) together with the predicate `IsMixed`.
-/

@[expose] public section

namespace Research

variable {ι κ : Type*}

/-- "All entries in [0, 1]": the payoff matrix `A` (either `R` or `C` of the problem) has
every entry between `0` and `1`. -/
def IsPayoffMatrix (A : ι → κ → ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

/-- "Probability vector" (`x ∈ Δ_m`, `y ∈ Δ_n`): nonnegative entries summing to `1`. -/
def IsMixed {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- `(A y)_i = ∑_j A i j * y j`: the `i`-th entry of the matrix–vector product `A y`.
With `A = R` this is the row player's payoff for pure row `i` against `y`. -/
def mulVecAt [Fintype κ] (A : ι → κ → ℝ) (y : κ → ℝ) (i : ι) : ℝ :=
  ∑ j, A i j * y j

/-- `(xᵀ A)_j = ∑_i x i * A i j`: the `j`-th entry of the vector–matrix product `xᵀ A`.
With `A = C` this is the column player's payoff for pure column `j` against `x`. -/
def vecMulAt [Fintype ι] (x : ι → ℝ) (A : ι → κ → ℝ) (j : κ) : ℝ :=
  ∑ i, x i * A i j

/-- `xᵀ A y = ∑_i ∑_j x i * A i j * y j`: the bilinear form (expected payoff under the
profile `(x, y)` for payoff matrix `A`). -/
def bilin [Fintype ι] [Fintype κ] (x : ι → ℝ) (A : ι → κ → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

/-- Row player's regret `f1(x, y) = max_i (R y)_i − xᵀ R y`. The maximum over the finite
nonempty index type `ι` is `Finset.sup'` over `Finset.univ` (an attained maximum, since `ℝ`
is linearly ordered). -/
noncomputable def f1 [Fintype ι] [Nonempty ι] [Fintype κ]
    (R : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => mulVecAt R y i) - bilin x R y

/-- Column player's regret `f2(x, y) = max_j (xᵀ C)_j − xᵀ C y`, the maximum being
`Finset.sup'` over all of the finite nonempty index type `κ`. -/
noncomputable def f2 [Fintype ι] [Fintype κ] [Nonempty κ]
    (C : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => vecMulAt x C j) - bilin x C y

/-- `(x, y)` is an `s`-approximate Nash equilibrium of the game `(R, C)`: `x` and `y` are
mixed strategies, `f1(x, y) ≤ s` and `f2(x, y) ≤ s`. -/
def IsApproxNash [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (R C : ι → κ → ℝ) (s : ℝ) (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  IsMixed x ∧ IsMixed y ∧ f1 R x y ≤ s ∧ f2 C x y ≤ s

/-- Membership of the point `(r1, r2)` in the `s`-kite
`K_s = {(r1, r2) : r1, r2 ≥ 0, (1 − s)·r1 + s·r2 ≤ s and s·r1 + (1 − s)·r2 ≤ s}`.
(The side condition `s ∈ (0, 1/2)` is a hypothesis of the theorems, not of this predicate.) -/
def InKite (s r1 r2 : ℝ) : Prop :=
  0 ≤ r1 ∧ 0 ≤ r2 ∧ (1 - s) * r1 + s * r2 ≤ s ∧ s * r1 + (1 - s) * r2 ≤ s

/-- The hypothesis of claim (b):
`max{(1 − r)(1 − X) + r(1 − Y), r(1 − X) + (1 − r)(1 − Y)} > r`. -/
def WelfareHyp (r X Y : ℝ) : Prop :=
  r < max ((1 - r) * (1 - X) + r * (1 - Y)) (r * (1 - X) + (1 - r) * (1 - Y))

end Research
