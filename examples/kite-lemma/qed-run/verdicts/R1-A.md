# Verdict R1-A — welfare cap (b) and sharpness (c)

**Verdict: accept**

Scope: `attempts/R1-A.md`, `lean/Research/WelfareCap.lean`, the `welfare_cap` / `welfare_cap_sharp`
bodies in `lean/Research/Main.lean`. Claim (a) `kite_mixing` and `Kite.lean` are not judged here
(I only scanned `Kite.lean` for declarations that could change the meaning of the (b)/(c) targets).

## What I checked independently

- **Own `qed audit --json` run**: exit 0; all six checks `pass` (`source_scan` 5 files, `build` clean
  build of 5 modules, `kernel_sorry`, `axioms` with `project_axioms: []`, `statement_integrity`,
  `kernel_replay` 4 modules).
- **Fingerprints** (audit output vs `lean/qed-lock.json` vs `problem.md`, all three agree):
  - `Research.welfare_cap`: `sha256:a1966c8b…3b3808`, statement text identical to the locked one.
  - `Research.welfare_cap_sharp`: `sha256:278587c5…3c2837`, statement text identical to the locked one.
  - Both: `kind: theorem`, module `Research.Main`, axioms `[propext, Classical.choice, Quot.sound]`,
    `depends_on_definitions: [Research.WelfareHyp]`.
- **File times**: `qed-lock.json` mtime 03:46:10 (equal to `locked_at`, not later); `Defs.lean` mtime
  03:41:13 (before the lock). `WelfareCap.lean` 03:52:48, `Main.lean` 03:56:39, `Research.lean` 03:53:17.
  mtimes are weak evidence on their own; the fingerprint match is the stronger one.
- **`WelfareHyp`** in `Defs.lean` read directly: `r < max ((1-r)*(1-X) + r*(1-Y)) (r*(1-X) + (1-r)*(1-Y))`,
  which is problem.md's hypothesis of (b). No `notation`, `macro`, `instance`, `attribute`, `axiom`,
  `set_option` or shadowing declaration in `WelfareCap.lean`, `Main.lean` or `Kite.lean` that could
  change what `max`, `<`, `/` or `WelfareHyp` mean in the targets (`Kite.lean` has only two
  `open Classical in`, scoped to single declarations).
- **Cited Mathlib lemmas**, all 15 run through `qed search --check`: every name exists and its type is as
  the attempt uses it. In particular `div_lt_iff₀ : 0 < c → (b / c < a ↔ b < a * c)`,
  `div_lt_one : 0 < b → (a / b < 1 ↔ a < b)`, `lt_max_iff : c < max a b ↔ c < a ∨ c < b`,
  `lt_min : a < b → a < c → a < min b c`, `min_le_left/right`, `half_pos`, `sub_pos`, `sub_nonneg`,
  `mul_nonneg`, `mul_pos`, `div_nonneg`, `le_of_lt`, `zero_le_one`, `le_refl`.
- **Falsification of the steps the attempt did not test itself** (exact rationals, evidence only):
  - `R1-A verdict: L5 witness incl r near 0, near 1/2, eps large` — 459 cases, NO_COUNTEREXAMPLE.
    r ∈ {1e-1..1e-12, 1/2 − 1e-1..1/2 − 1e-12, i/40}, ε ∈ {1..1e-12, 3, 1e6, 1/3, 7/5}; claim tested:
    0 ≤ X ≤ 1, WelfareHyp r X 1, bound − ε < X + 1, and additionally X + 1 < bound (consistency with (b)).
  - `R1-A verdict: L1 and (b) on boundary grid X,Y in {0,1} and r extremes` — 16,396 cases,
    NO_COUNTEREXAMPLE. X, Y ∈ {i/24} ∪ {1e-9, 1 − 1e-9} (includes 0 and 1), same r set.
- **Hand re-derivation** of every step of the prose (below).

## Step-by-step

- **L1.** Case split by `lt_max_iff` is legitimate (it is an iff). Identities
  (1−r)(a+b) − ((1−r)a + r b) = (1−2r) b and (1−r)(a+b) − (r a + (1−r) b) = (1−2r) a are correct;
  both right sides are ≥ 0 from r ≤ 1/2 and a, b ≥ 0 (i.e. X, Y ≤ 1). Holds.
- **L2.** 1 − r ≥ 1/2 > 0, division is legitimate; a + b = 2 − X − Y. Holds, including r ≤ 0 and r = 1/2.
- **(b).** Only r < 1/2, X ≤ 1, Y ≤ 1 and the hypothesis are used; all are granted by the locked statement.
  No hypothesis is used that the statement does not grant. Edge cases: X = Y = 1 makes the hypothesis
  r < 0, false, so vacuous; X = Y = 0 gives 0 < 2 − r/(1−r), true as r/(1−r) < 1; r → 1/2 gives bound → 1
  and 1 − r stays ≥ 1/2; r → 0 gives bound → 2 with a, b not both 0 forced by the strict hypothesis.
- **L4.** r < 1 − r from 2r < 1, 1 − r > 0, so r/(1−r) < 1. Holds.
- **L3.** 1 − X = r/(1−r) + δ, 1 − Y = 0; (1−r)(r/(1−r) + δ) = r + (1−r)δ needs 1 − r ≠ 0, granted by
  r < 1; (1−r)δ > 0. Holds.
- **L5 / (c).** δ = min(ε/2, 1−q) > 0 by L4; X = (1−q) − δ ≥ 0 by δ ≤ 1−q; X ≤ 1 by q ≥ 0 (uses r ≥ 0)
  and δ > 0; Y = 1; hypothesis by L3; X + Y = 2 − q − δ > 2 − q − ε by δ ≤ ε/2 < ε. Large ε: δ = 1 − q,
  X = 0, Y = 1, hypothesis reads r < 1 − r, bound − ε < 1 since ε > 2(1−q) > 1 − q. r → 1/2: 1 − q → 0+,
  X is squeezed into [0, 1 − q) and stays ≥ 0. r → 0: q → 0+, X ≤ 1 still holds. Holds.

## Objections

1. **L4 / `one_sub_div_pos` carries an unused hypothesis.** The Lean statement takes `hr0 : 0 < r`, but
   neither the Lean proof nor the prose argument for L4 uses it (r < 1/2 alone suffices). Cosmetic:
   the lemma is true and merely weaker than it could be; it does not affect (c), where 0 < r is
   available and is genuinely needed one step later (q ≥ 0 for X ≤ 1).
2. **"Status" section: edits outside the stated remit.** The attempt added `public import
   Research.WelfareCap` to `Main.lean` and to `lean/Research.lean`. It discloses this itself. It does not
   touch any statement (fingerprints unchanged), so this is a process note, not a mathematical objection.
3. **"Tool runs": the transient `✗ build` refusals were not diagnosed by the attempt** ("my reading — not
   verified"). `record.md` attributes them to concurrent audits deleting each other's build outputs and
   says the tool now serializes them. My audit run on the current sources is clean, so nothing in the
   result rests on those runs; the attempt's own explanation remains its unverified reading.
4. **"Tool runs": L5 was not falsified by the attempt** (it relied on R0 run 002). Now covered by my 459-case
   run above, including the regimes R0 did not stress together (ε up to 1e6 with r within 1e-12 of 0 and
   of 1/2).
5. **Timestamps of the attempt's own audit runs (04:05:20) cannot be confirmed by me**; only that an audit
   run now reproduces the same verdict and the same per-target axioms and dependencies.

None of these is a gap in the proof of (b) or (c).

## Sub-lemmas I consider fully established

Machine-checked (clean build, standard axioms only, kernel replay) and re-derived by hand:

- `Research.welfareHyp_sum` (L1)
- `Research.welfare_cap_of_le_half` (L2)
- `Research.one_sub_div_pos` (L4)
- `Research.welfareHyp_witness` (L3)
- `Research.welfare_cap_sharp_witness` (L5)
- `Research.welfare_cap` — locked target (b), fingerprint matches
- `Research.welfare_cap_sharp` — locked target (c), fingerprint matches

## Prose vs Lean

The prose follows the Lean proof lemma for lemma; no step of the prose is absent from the Lean and
vice versa. Differences, none substantive:

- L1: the prose gives the two explicit identities; Lean closes each case with `nlinarith` fed the single
  product fact `0 ≤ (1 − 2r)·(1 − Y)` (resp. `(1 − X)`), the same fact the prose uses.
- L2: prose writes r < (a+b)(1−r) directly; Lean has r < (1−r)(a+b) from L1 and lets `nlinarith` commute
  the product before `div_lt_iff₀`.
- L3: Lean isolates the identity as `e` via `field_simp; ring` and rewrites; prose does the same computation.
- L4: prose and Lean agree, and both leave `0 < r` unused (objection 1).
- (b)/(c) in `Main.lean`: one-line applications of L2 and L5 exactly as described; the witness for (c) is
  X = 1 − r/(1−r) − min(ε/2, 1 − r/(1−r)), Y = 1 in both.
- The attempt says the unused-variable warnings are on `hr0`, `hX0`, `hY0` of `welfare_cap`; my audit
  shows those three plus `hs` of `kite_mixing` (other prover's target, outside this attempt).

## Not verified by me

- Whether the fingerprint hashes the bodies of the definitions a target depends on, or only the statement
  text and dependency list. I relied on reading `Defs.lean` and on its mtime preceding the lock.
- Anything about `kite_mixing` beyond its fingerprint matching in the same audit run.
