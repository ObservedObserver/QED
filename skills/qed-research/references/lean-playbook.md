# Lean 4 / Mathlib playbook for provers

The Lean project is `.math-research/lean/` (library `Research`, Mathlib shared with the QED
base project — do not run `lake update`). Run commands from inside the workspace.

## The inner loop

1. **State** the lemma with `:= by sorry` and build only your module:
   `cd .math-research/lean && lake build Research.<YourModule>`.
   (Avoid bare `lake build` when the project has many modules or other agents are active:
   `lake build` schedules every independent module across all CPU cores, and each Mathlib
   `lean` worker uses 2–4 GB RAM. When checking a scratch file, use `lake env lean -M 6144`.)
   A statement that does not typecheck is the most common first failure.
2. **Sketch** the proof as a chain of `have h1 : ... := by sorry` steps. Build again. Now the
   *structure* is checked and each `sorry` is a small independent goal.
3. **Close** the steps one at a time. Try automation first (`simp`, `omega`, `linarith`,
   `nlinarith [...]`, `positivity`, `ring`, `field_simp`, `gcongr`, `norm_num`, `decide`,
   `grind`, `aesop`, `exact?`), then explicit lemmas.
4. **Audit**: `qed audit --json` (target) or `qed ledger add -t <Name>` (reusable lemma — scoped to
   the lemma's import closure, so it does not wipe or rebuild unrelated modules).

## Module discipline (important for computational / certificate proofs)

- **Keep module count moderate (~3–25 cohesive files).** Splitting into 100+ tiny shards slows
  down clean `qed audit` dramatically because every module reloads Mathlib imports; conversely,
  packing giant brute-force `decide`/`rfl` terms into one mega-file risks OOM or crashing
  `leanchecker`. Prefer compact algebraic/symbolic checkers over huge literal tables, and group
  related cases into medium-sized modules.
- **Prune dead `.lean` files before final audit.** Move superseded scratch files out of
  `lean/Research/` into `attempts/retired-lean/` so `qed audit` only builds and replays live code.

Never leave a step "to be filled later" in a file you report as finished.

## Finding lemmas (do this instead of guessing names)

```bash
qed search sum range succ              # keyword search over Mathlib declarations
qed search --check Finset.sum_range_succ Nat.succ_le_iff   # exact signature, or "DOES NOT EXIST"
qed search --loogle "Finset.sum _ _ ≤ Finset.sum _ _"       # search by type pattern
```

Inside a proof, `exact?`, `apply?`, `rw?` and `simp?` ask Lean for candidates; replace them
by what they print before finishing.

## Things that go wrong

- **Numeric types.** `(n : ℕ) - 1` truncates at 0 and `/` on ℕ and ℤ floors. State over ℝ or ℚ
  when the mathematics is real, and insert casts deliberately: `(n : ℝ)`. `push_cast`,
  `norm_cast`, `exact_mod_cast` move casts.
- **Edge cases the informal proof skipped**: empty `Finset`, `n = 0`, division by a quantity
  that can be zero (`x / 0 = 0` in Lean — a statement can become true or false for the wrong
  reason). Test these with `qed falsify` using exact arithmetic (`fractions.Fraction`).
- **`Finset.sup'`/`max'`** need a nonemptiness proof; `Finset.sup` needs an `OrderBot`.
- **Missing instances** (`Fintype`, `DecidableEq`, `Nonempty`): add them as hypotheses of the
  lemma only if the locked statement has them too.
- **Slow or timing-out proofs**: do not raise `maxHeartbeats` first; split the proof.
- **Import not cached** (`object file ... does not exist`): the base project may hold a
  partial Mathlib cache. Run `lake exe cache get <Module>` in the base project (see `qed-setup`).

## Forbidden in finished files

`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`,
`set_option debug.skipKernelTC`. The audit rejects all of them, and also catches a `sorry`
hidden behind a custom tactic, because it reads the kernel's axiom list, not your source text.

## Falsify scripts

For claims beyond a one-line `--claim`, write a script (keep it in `.math-research/falsify/`):

```python
from fractions import Fraction
from itertools import product
from qed_falsify import report

bad, n = [], 0
for a, b in product(range(-6, 7), repeat=2):
    n += 1
    if not (Fraction(a) ** 2 + Fraction(b) ** 2 >= 2 * a * b):
        bad.append({"a": a, "b": b})
report(checked=n, counterexamples=bad)
```

Run it with `qed falsify path/to/script.py --label "am-gm squares"`.
