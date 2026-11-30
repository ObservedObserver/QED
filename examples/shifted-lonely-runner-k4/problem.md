# Problem

<!-- Written once by `qed init`. Do not edit after the target statement is locked. -->

# Shifted Lonely Runner Conjecture for k = 4 (5 Runners with Arbitrary Shifts)

## Problem Statement

Consider the **Shifted Lonely Runner** problem for $k = 4$ moving runners (5 runners total, one stationary at $0$) on a unit circle $\mathbb{R}/\mathbb{Z}$:

Each of the 4 moving runners starts at an arbitrary initial position $s_i \in \mathbb{R}$ at time $t = 0$ and runs forever at a distinct positive integer speed $v_i \in \mathbb{Z}_{>0}$.

Prove the **Shifted Lonely Runner Conjecture for $k = 4$**:

> For every 4 distinct positive integers $v_0, v_1, v_2, v_3$ and every 4 real shifts $s_0, s_1, s_2, s_3 \in \mathbb{R}$, there exists a real time $t \in \mathbb{R}$ such that for all $i \in \{0, 1, 2, 3\}$, the distance from $t \cdot v_i + s_i$ to the nearest integer is at least $\frac{1}{5}$:
> $$\forall i \in \{0, 1, 2, 3\},\quad \forall m \in \mathbb{Z},\quad \frac{1}{5} \le \left| t \cdot v_i + s_i - m \right|.$$

## Formalization Requirement

Prove the exact locked Lean 4 theorem in `Research/Main.lean` with zero `sorry`, zero `admit`, zero custom `axiom`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```lean
theorem shifted_lonely_runner_four (v : Fin 4 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (s : Fin 4 → ℝ) :
    ∃ t : ℝ, ∀ i : Fin 4, ∀ m : ℤ, (1 / 5 : ℝ) ≤ |t * (v i : ℝ) + s i - (m : ℝ)|
```

**Important environment note:** Only the `Mathlib.Tactic` closure is precompiled in this Lake project. Use `import Mathlib.Tactic` (or specific cached submodules under it) — **never** write `import Mathlib`.

## Formal target

<!-- Filled in by the orchestrator after `qed lock`: theorem name, Lean statement, fingerprint. -->

- Theorem: _not locked yet_
- Fingerprint: _not locked yet_
