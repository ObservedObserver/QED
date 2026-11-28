# Attempt R1-A — welfare cap (b) and sharpness (c)

Direction (briefings/R1-A.md): prove the locked theorems `Research.welfare_cap` and
`Research.welfare_cap_sharp`.

## Status in one paragraph

Both locked theorems are proved in Lean, with no `sorry`. `qed audit --json` (run at
2026-11-28T04:05:20-0800, after the other prover's `kite_mixing` body had also landed) returned
`"verdict": "ACCEPTED"`, all six checks `pass`. Five auxiliary lemmas are in the verified ledger.
Statements, `Defs.lean`, the lock file and the ledger files were not edited by hand.

## Claims worked on

Notation: a = 1 − X, b = 1 − Y. `WelfareHyp r X Y` is r < max((1−r)a + r·b, r·a + (1−r)b).

- L1 `welfareHyp_sum`: r ≤ 1/2, X ≤ 1, Y ≤ 1, WelfareHyp r X Y ⟹ r < (1−r)(a + b).
- L2 `welfare_cap_of_le_half`: same hypotheses ⟹ X + Y < 2 − r/(1−r). (Strictly more general than (b):
  no r > 0, no X, Y ≥ 0, and r = 1/2 allowed.)
- L4 `one_sub_div_pos`: 0 < r < 1/2 ⟹ 0 < 1 − r/(1−r).
- L3 `welfareHyp_witness`: r < 1, δ > 0 ⟹ WelfareHyp r (1 − r/(1−r) − δ) 1.
- L5 `welfare_cap_sharp_witness`: for 0 < r < 1/2, ε > 0, with δ = min(ε/2, 1 − r/(1−r)) and
  X = 1 − r/(1−r) − δ: 0 ≤ X, X ≤ 1, WelfareHyp r X 1, and 2 − r/(1−r) − ε < X + 1.
- (b) `welfare_cap`, (c) `welfare_cap_sharp`: the locked targets.

## Natural-language argument

**L1.** Assume r ≤ 1/2, X ≤ 1, Y ≤ 1, so a ≥ 0, b ≥ 0 and 1 − 2r ≥ 0. A real number is below a max of two
numbers iff it is below one of them (`lt_max_iff`), so either (i) r < (1−r)a + r·b or (ii) r < r·a + (1−r)b.
In case (i): (1−r)(a+b) − ((1−r)a + r·b) = (1−2r)·b ≥ 0 as a product of two nonnegative numbers, hence
r < (1−r)a + r·b ≤ (1−r)(a+b). In case (ii): (1−r)(a+b) − (r·a + (1−r)b) = (1−2r)·a ≥ 0, hence
r < (1−r)(a+b). ∎

**L2.** r ≤ 1/2 gives 1 − r > 0. By L1, r < (a+b)(1−r); dividing by the positive number 1 − r
(`div_lt_iff₀`: for c > 0, p/c < q ⟺ p < q·c) gives r/(1−r) < a + b = 2 − X − Y, i.e.
X + Y < 2 − r/(1−r). ∎ No division by zero occurs: 1 − r ≥ 1/2.

**(b).** Apply L2 with r ≤ 1/2 obtained from r < 1/2. The hypotheses 0 < r, 0 ≤ X, 0 ≤ Y are not used
(consistent with R0 falsify runs 005 and 011). ∎

**L4.** 1 − r > 0 and r < 1 − r (as 2r < 1), so r/(1−r) < 1 (`div_lt_one`), so 1 − r/(1−r) > 0. ∎

**L3.** Let r < 1, δ > 0, X = 1 − r/(1−r) − δ, Y = 1. Then 1 − X = r/(1−r) + δ and 1 − Y = 0, so the first
argument of the max is (1−r)(r/(1−r) + δ) + r·0 = r + (1−r)δ (using 1 − r ≠ 0), and (1−r)δ > 0. So
r < first argument ≤ max. ∎

**L5 and (c).** Let 0 < r < 1/2, ε > 0, q = r/(1−r), δ = min(ε/2, 1 − q), X = 1 − q − δ, Y = 1.
- δ > 0: ε/2 > 0 and 1 − q > 0 (L4), and a min of two positives is positive (`lt_min`).
- 0 ≤ X: δ ≤ 1 − q (`min_le_right`), so X = (1 − q) − δ ≥ 0. This is where r < 1/2 is used.
- X ≤ 1: q ≥ 0 (quotient of r ≥ 0 by 1 − r ≥ 0) and δ > 0, so X = 1 − q − δ ≤ 1.
- 0 ≤ Y ≤ 1: Y = 1.
- WelfareHyp r X Y: L3 with r < 1 and δ > 0.
- 2 − q − ε < X + Y: X + Y = 2 − q − δ and δ ≤ ε/2 < ε (`min_le_left`, ε > 0). ∎

## Lean declarations produced

`lean/Research/WelfareCap.lean` (new; `module`, `public import Research.Defs`,
`Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Ring`; `public section`,
`namespace Research`):

```lean
theorem welfareHyp_sum (r X Y : ℝ) (hr : r ≤ 1 / 2) (hX1 : X ≤ 1) (hY1 : Y ≤ 1)
    (h : WelfareHyp r X Y) : r < (1 - r) * ((1 - X) + (1 - Y))
theorem welfare_cap_of_le_half (r X Y : ℝ) (hr : r ≤ 1 / 2) (hX1 : X ≤ 1) (hY1 : Y ≤ 1)
    (h : WelfareHyp r X Y) : X + Y < 2 - r / (1 - r)
theorem one_sub_div_pos (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) : 0 < 1 - r / (1 - r)
theorem welfareHyp_witness (r δ : ℝ) (hr : r < 1) (hδ : 0 < δ) : WelfareHyp r (1 - r / (1 - r) - δ) 1
theorem welfare_cap_sharp_witness (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    0 ≤ 1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) ∧
      1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) ≤ 1 ∧
      WelfareHyp r (1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r))) 1 ∧
      2 - r / (1 - r) - ε < 1 - r / (1 - r) - min (ε / 2) (1 - r / (1 - r)) + 1
```

Edits outside the new file:
- `lean/Research/Main.lean`: body of `welfare_cap` is now
  `welfare_cap_of_le_half r X Y (le_of_lt hr) hX1 hY1 h`; body of `welfare_cap_sharp` is
  `obtain ⟨h0, h1, hw, hb⟩ := welfare_cap_sharp_witness r hr0 hr ε hε` /
  `exact ⟨_, 1, h0, h1, zero_le_one, le_refl 1, hw, hb⟩`. Statements untouched.
  **One edit beyond "sorry bodies only":** I added the line `public import Research.WelfareCap` to
  `Main.lean` (needed for the bodies to see the lemmas), and the same line to `lean/Research.lean`.
- Mathlib names used, all confirmed with `qed search --check`: `lt_max_iff`, `div_lt_iff₀`, `sub_pos`,
  `div_lt_one`, `min_le_left`, `min_le_right`, `lt_min`, `half_pos`, `sub_nonneg`, `mul_nonneg`, `mul_pos`,
  `div_nonneg`, `le_of_lt`, `zero_le_one`, `le_refl`. Tactics `linarith`, `nlinarith`, `field_simp`, `ring`
  cannot be checked by name; they are in scope via the three `Mathlib.Tactic.*` imports (build confirms).

## Tool runs

**`qed falsify falsify/r1a_lemmas.py --label "R1-A lemmas L1-L4 ..."`** (before writing any Lean) →
`falsify: NO_COUNTEREXAMPLE (9.38s, 581117 cases checked)`; hypothesis true in 533,786 of the L1/L2 cases.
Log: `falsify/025-r1-a-lemmas-l1-l4-sum-form-r-1-2-general.json`. Exact rationals; r ∈ [−3, 1/2] (incl. 1/2),
X, Y ∈ [−3, 1] plus 1 − 1e-6, 1 − 1e-12, −1e6, plus points at distance 1e-1/1e-6/1e-12 inside the hypothesis
boundary; L3 with r ∈ [−2, 1), δ from 1e-12 to 7. L5 itself was not separately falsified: it is the R0 witness
(`falsify/002`, 7,650 cases) restated. Evidence only.

**`lake build`**: `WelfareCap.lean` compiled on the first build; full project build succeeded after the
`Main.lean` edits. No compiler error category was hit in my files. Remaining diagnostics are
`unusedVariables` linter warnings on `hr0`, `hX0`, `hY0` of `welfare_cap` (audit category `other`); they are
binders of the locked statement and were left alone.

**`qed ledger add`**:
- `ledger += Research.welfareHyp_sum  [Classical.choice, Quot.sound, propext]`
- `ledger += Research.welfare_cap_of_le_half  [Classical.choice, Quot.sound, propext]`
- `ledger += Research.welfareHyp_witness  [Classical.choice, Quot.sound, propext]`
- `Research.one_sub_div_pos`: REFUSED twice, then added on the third try.
  Refusals read `QED audit — REJECTED ... ✗ build  lake build failed: see raw output`, other checks
  `not run because the build failed`. I did not capture the raw build output. The third run (unchanged
  source) gave `"ok": true`, fingerprint `sha256:449afff8…cacf1c`. My reading — not verified — is that the
  failed runs coincided with the concurrent prover's edits/builds in the same project
  (`Research/Kite.lean` and the `Main.lean` import appeared during that window).
- `Research.welfare_cap_sharp_witness`: REFUSED once with the same `✗ build` message, then
  `ledger += Research.welfare_cap_sharp_witness  [Classical.choice, Quot.sound, propext]` on retry.

**`qed audit --json`** (two runs, both `"ok": true, "verdict": "ACCEPTED"`; second at 04:05:20):
- `source_scan` pass — 5 file(s) scanned, no forbidden constructs
- `build` pass — clean `lake build` of 5 module(s)
- `kernel_sorry` pass — no audited declaration depends on sorryAx
- `axioms` pass — only propext, Classical.choice, Quot.sound; `project_axioms: []`
- `statement_integrity` pass — targets are theorems and match their locked statements
- `kernel_replay` pass — leanchecker replayed 4 module(s)
- `Research.welfare_cap`: axioms [Classical.choice, Quot.sound, propext], uses `WelfareHyp`,
  `welfare_cap_of_le_half`. `Research.welfare_cap_sharp`: same axioms, uses `WelfareHyp`,
  `welfare_cap_sharp_witness`.
The audit covers all three targets; `kite_mixing` passing is the other prover's work, not checked by me.

## What is NOT done

- No independent (adversarial) verification of the argument or of the Lean files has happened yet.
- The cause of the three transient `✗ build` refusals was not diagnosed (raw output not saved).
- Nothing was proved about optimality beyond (c) as stated (e.g. that the supremum is not attained is
  only what (b)'s strict inequality gives; no statement about r ∈ [1/2, 1) or r ≤ 0 for (c)).
- L2 for r ≤ 0 / r = 1/2 and X, Y < 0 is proved in Lean but is not part of problem.md's claims.
- The linter warnings on the unused hypotheses of the locked `welfare_cap` remain.
