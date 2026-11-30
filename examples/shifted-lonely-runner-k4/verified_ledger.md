# Verified ledger

Only `qed ledger add` and `qed ledger exclude` write to this file. Every entry below compiled in a clean
build and passed the zero-cheating audit (no `sorryAx`, standard axioms only) at
the recorded statement fingerprint. Provers may use these lemmas without
re-proving them: `import` the listed module.

Anything not listed here is a conjecture, however convincing its prose.

## Excluded (dead ends established by a counterexample)

- **False:** The same theorem holds with radius 21/100 — counterexample `{"k": 1}` (`falsify/003-stronger-radius.json`)

## Verified lemmas

### `Research.shifted_1234`

The exact 1/5 bound for speeds (1,2,3,4) and arbitrary real shifts.

- Import: `import Research.TightCases`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:e02cfe3873ecd8580ad1736b638dd484e1eb353bbeedbea255a115b5d39a8781`
- Verified: 2026-11-29T12:55:51-0800

```lean
∀ (s : Fin 4 → ℝ), ∃ t, ∀ (i : Fin 4) (m : ℤ), 1 / 5 ≤ |t * ↑(![1, 2, 3, 4] i) + s i - ↑m|
```

### `Research.shifted_1346`

The exact 1/5 bound for speeds (1,3,4,6) and arbitrary real shifts.

- Import: `import Research.TightCases`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:62f24aa4ea1abefc6a480faeee322936327efbcf85b3e39f4636680bc5def63b`
- Verified: 2026-11-29T12:57:36-0800

```lean
∀ (s : Fin 4 → ℝ), ∃ t, ∀ (i : Fin 4) (m : ℤ), 1 / 5 ≤ |t * ↑(![1, 3, 4, 6] i) + s i - ↑m|
```

### `Research.shifted_1347`

The exact 1/5 bound for speeds (1,3,4,7) and arbitrary real shifts.

- Import: `import Research.TightCases`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:16be3508c47ee0dfda189354d312c2937bbc5413b5dee9336a0b173e47d7362a`
- Verified: 2026-11-29T12:58:11-0800

```lean
∀ (s : Fin 4 → ℝ), ∃ t, ∀ (i : Fin 4) (m : ℤ), 1 / 5 ≤ |t * ↑(![1, 3, 4, 7] i) + s i - ↑m|
```

### `Research.shifted_four_of_bounded_and_plane_coverage`

A primitive-speed reduction to speeds at most 1000 and a quarter-radius bound for two-parameter trajectories.

- Import: `import Research.Reduction`
- Axioms: Classical.choice, Quot.sound, propext
- Fingerprint: `sha256:4c2a06f6f798d8f3950c98c445125b54206b9e0cf1ea196ae649dd7fc0123666`
- Verified: 2026-11-29T12:58:46-0800

```lean
(∀ (v : Fin 4 → ℕ),
    (∀ (i : Fin 4), 0 < v i) → Function.Injective v → (∀ (i : Fin 4), v i ≤ 1000) → Research.Centered v (3 / 10)) →
  (∀ (v : Fin 4 → ℕ) (w : Fin 4 → ℤ),
      (∀ (i : Fin 4), 0 < v i) →
        Function.Injective v → (¬∃ τ, ∀ (i : Fin 4), ↑(w i) = τ * ↑(v i)) → Research.CenteredPlane v w (1 / 4)) →
    ∀ (v : Fin 4 → ℕ),
      (∀ (i : Fin 4), 0 < v i) →
        Function.Injective v → ∀ (s : Fin 4 → ℝ), ∃ t, ∀ (i : Fin 4) (m : ℤ), 1 / 5 ≤ |t * ↑(v i) + s i - ↑m|
```
