# Verdict R1-cross — R1-A and R1-B read side by side

**Verdict: accept both drafts (R1-A for (b), (c); R1-B for (a)), with the corrections in §2–§3
applied to any text that is reused outside the attempts. One ledger entry needs rewording (§3.1).**

Inputs read: `problem.md`, `attempts/R1-A.md`, `attempts/R1-B.md`, `verdicts/R0-formalize.md`,
`verdicts/R1-A.md`, `verdicts/R1-B.md`, `verified_ledger.md` / `.json`, `verdicts/final/audit.md`,
`verdicts/ledger-audit/audit.md`, `record.md`, the four files under `lean/Research/` (read only),
`falsify/005, 009, 011, 016, 021, 024, 030` logs. No file under `lean/`, no ledger file and no lock
file was edited. I did not re-run `qed audit` (two independent verifier runs plus
`verdicts/final` already exist on unchanged sources: `Kite.lean` 03:56:19, `Main.lean` 03:56:39,
`WelfareCap.lean` 03:52:48, `Defs.lean` 03:41:13, lock 03:46:10).

Nothing below invalidates a step of either proof. Every item is about what the two drafts, the
R0 verdict, the ledger and the record say *about* the results.

## 1. Shared blind spots (present in both drafts, invisible from either one alone)

1. **Nobody has compared anything with the source paper.** R1-B says so (§7); R1-A is silent;
   `verdicts/R0-formalize.md` checks fidelity to `problem.md` only; `briefings/literature.md` §4
   records that the paper could not be located. So "Lemma 2.3(a)", "the welfare-cap step of
   Lemma 2.3(b)" and "the bound 7/4 used in the paper" are attributions taken from `problem.md`
   and verified by no one. (Arithmetic only: 2 − (1/5)/(4/5) = 7/4 is correct.) Both drafts are
   proofs of the `problem.md` claims, not certified reconstructions of the paper's lemma.
2. **Both drafts report locked hypotheses as unused and stop there.** R1-A: `0 < r`, `0 ≤ X`,
   `0 ≤ Y` in (b). R1-B: `s < 1/2` and the two nonnegativity conjuncts of `InKite` in (a). Four of
   the hypotheses of the three locked statements are dead weight for these proofs, and (a) is
   additionally true with no kite hypothesis at all (R0 disclosure 1). Neither draft asks whether
   this signals a statement weaker than the source intends; given item 1 that question cannot be
   answered inside this workspace. It must be disclosed, not resolved by assertion.
3. **"Unused in this proof" is written in both drafts in words that read as "unnecessary" /
   "needed".** R1-A: "Strictly more general than (b)" is justified (it is a ledger lemma,
   `welfare_cap_of_le_half`). R1-B: "`hs0` … needed", "Used: `hR`, `hC`" is a statement about one
   proof term only (caught by verdicts/R1-B objection 2). The two drafts use the same word
   "used" with different strength; only R1-A's version is backed by a ledger entry.
4. **Both drafts rest their headline on a whole-project `qed audit` run made while the other
   prover was auditing in the same build directory, and both explain the transient failures by a
   race without raw output.** R1-A: "not verified … raw output not saved". R1-B: asserts the race
   as fact; its evidence is one `missing_import` diagnostic about a wiped `.olean` plus a
   successful plain `lake build` afterwards. The cause is plausible and `record.md` adopts it, but
   the three `✗ build` refusals of R1-A and the three of R1-B have no captured compiler output.
   No result depends on those runs: `verdicts/final` (04:10:25), `verdicts/ledger-audit`
   (04:11:09) and both verifiers' own audits passed afterwards on unchanged sources.
5. **Both drafts, and both verifiers, treat the `nlinarith` calls as "the same argument as the
   prose".** In `welfareHyp_sum`, `welfare_cap_of_le_half`, `kite_row_mix`, `kite_col_mix` the
   prose identity (e.g. f1(x′, y) = a·r1 + (1−a)(S1 − x̂ᵀRy)) is not a Lean statement; Lean is
   given the ingredients and finds a certificate. The theorems are kernel-checked, so this is not
   a gap, but "the prose follows the Lean lemma for lemma" holds at the level of lemma statements
   and supplied facts, not of individual equations.
6. **New definitions outside the locked `Defs.lean`.** `kite_mixing_explicit` is stated through
   `kiteWitness`, `bestRow`, `bestCol`, `pureStrat`, `mixv` (all in `Kite.lean`, written by the
   prover, never reviewed at R0). Its ledger entry therefore means exactly what those bodies
   mean. verdicts/R1-A lists "does the fingerprint hash definition bodies?" as not verified;
   verdicts/R1-B does not raise it. Reading `src/qed/audit.py` (`fingerprint`, lines 166–194): the
   hash includes type and body of every project `def` the statement depends on, and the ledger
   audit lists `kiteWitness`, `bestRow`, `bestCol`, `mixv` under `depends_on_definitions`. I read
   the source; I did not test it by mutating a definition. The body of `kiteWitness` was read by
   the R1-B verifier and by me and is the three-case profile of the prose.

## 2. Contradictions

1. **`verdicts/R0-formalize.md` item 11 vs R1-A (resolved in favour of R1-A).** R0 verdict:
   "the strict hypothesis and `Y ≥ 0`-type bounds are genuinely used (consistent with falsify
   runs 004, 007, 008, 009)". R1-A: "The hypotheses 0 < r, 0 ≤ X, 0 ≤ Y are not used", and the
   ledger lemma `Research.welfare_cap_of_le_half` proves (b) from `r ≤ 1/2`, `X ≤ 1`, `Y ≤ 1` alone.
   Run 009's counterexamples all have `Y > 1` (e.g. X = 0, Y = 39/20); run 011 (only upper bounds)
   found none. So the *upper* bounds are the ones used; the R0 sentence names the wrong side.
   Neither R1 verdict noticed the conflict. The R0 verdict's accept is unaffected (it concerns
   statement fidelity).
2. **`verdicts/R0-formalize.md` disclosure 6 vs R1-B.** R0: "`hR`, `hC` … a proof may not use
   them". R1-B's proof uses both (one per case). No conflict once read as "need not"; flagged
   already by verdicts/R1-B objection 2. Stated here because R1-B's "Used:" list and R0's remark
   will sit next to each other in a paper.
3. **R1-B §7 vs the ledger as it now stands.** R1-B: "Nothing here says the construction fails
   outside K_s." Since 04:16:33 the ledger's Excluded section contains run 030 (the R1-B
   verifier's exact counterexample). Not an error in the draft (it predates the run), but the
   sentence is now out of date.
4. **Diagnostics lists differ.** R1-A reports three unused-variable warnings (`hr0`, `hX0`,
   `hY0`), R1-B and both audits report four (plus `hs`). R1-A's own second audit (04:05:20) ran
   after `kite_mixing` had its body, so its output contained the fourth; the draft lists only the
   ones in its own target. Harmless, already noted in verdicts/R1-A.
5. **Timestamps that cannot be reconciled from the files.** R1-B quotes its ACCEPTED audit as
   "126.9 s, timestamp 04:01:13". The ledger records `welfareHyp_witness` (R1-A's admission, a
   separate audit process) as verified at 04:01:13 as well, and R1-B's own `kite_row_mix` at
   04:02:30. Under the race explanation both drafts give, overlapping clean builds destroy each
   other, yet all three runs passed. Either the runs did not overlap as the timestamps suggest,
   or the race is not deterministic, or a timestamp is misquoted; the workspace does not let me
   decide. Likewise R1-A's 04:05:20 audit cannot be confirmed (verdicts/R1-A objection 5).
   Consequence: neither draft's *quoted* audit run should be cited; cite `verdicts/final/audit.md`.
6. **No mathematical contradiction between the drafts**, and none between either draft and the
   seven Excluded entries: run 015 (triangle) violates the 4th kite inequality in the column case;
   run 018 has entries of C above 1 in a row-mix case, which `kite_row_mix` excludes by
   `IsPayoffMatrix C` ("R arbitrary" in R1-B is about R only); runs 004/007/008/009 are outside
   the hypotheses of `welfare_cap_of_le_half` or change the constant/strictness.

## 3. Overclaims (prose stronger than the ledger)

1. **Ledger, Excluded entry for run 030 — text and witness do not match.** The entry reads
   "without the third kite inequality s*r1 + (1-s)*r2 <= s". In `Defs.lean` the third conjunct of
   `InKite` is `(1 - s) * r1 + s * r2 ≤ s`; `s * r1 + (1 - s) * r2 ≤ s` is the fourth. The listed
   counterexample (regrets (1/2, 0), s = 1/4, row case) violates the third conjunct
   (3/8 > 1/4) and *satisfies* the formula printed in the entry (1/8 ≤ 1/4). verdicts/R1-B has it
   right ("conjunct 3 fails"); the label passed to the ledger has the formula of the other
   conjunct. The printed-formula variant happens to be false too: the third counterexample in
   `falsify/030-…json` (regrets (0, 1/2), column case, after-regrets (1/2, 1/4)) refutes it — I
   re-derived both instances by hand. Needed: reword the entry to
   "(1-s)*r1 + s*r2 <= s", or pair the current wording with the third counterexample. I did not
   edit the ledger.
2. **R1-B C0 and the `kite_scalar` docstring: "equivalence" / "exactly when".** Ledger:
   one implication only. Caught by verdicts/R1-B objection 1; repeated here because the ledger
   note is correct ("imply") while the Lean docstring and the attempt are not.
3. **`record.md`, R0-falsify note: "the kite matched the exact region where one-sided
   best-response mixing succeeds (falsify/024)".** Run 024 is 2002 sampled points
   (`no_counterexample`, evidence only). The ledger contains no exact-region statement; it
   contains one sufficient-condition theorem per side and one excluded instance (run 030). R1-B §7
   words this correctly ("numerical evidence only"); the record does not.
4. **"Explicit witness" (R1-B, ledger note of `kite_mixing_explicit`, `record.md`).** The witness
   is a `noncomputable` term using `Classical.choose` and classical case distinction. Disclosed in
   R1-B §3/§7 and verdicts/R1-B objection 3; the ledger note and the record line omit the
   qualifier. The choice-free content in the ledger is `kite_row_mix` / `kite_col_mix`.
5. **Status of the three locked targets.** Both drafts and both verdicts say the targets are
   "proved" / "fully established". They are not entries of `verified_ledger.md`, whose header says
   "Anything not listed here is a conjecture". Their status rests on `verdicts/final/audit.md`
   (ACCEPTED, fingerprints equal to the lock) — sufficient, but it is the audit report, not the
   ledger, that must be cited for (a), (b), (c).
6. **R1-A, L5 bullet "0 ≤ X: … This is where r < 1/2 is used."** Misattributed: 0 ≤ X needs only
   δ ≤ 1 − q (`min_le_right`), true for any r. `r < 1/2` enters one bullet earlier, through L4
   (1 − q > 0, hence δ > 0, hence `WelfareHyp` via L3). The Lean proof has it the right way round
   (`hp` feeds `hδ`). Missed by verdicts/R1-A, which repeats "X ≥ 0 by δ ≤ 1 − q" without noting
   the sentence. Prose slip, no effect on the result.
7. **R1-A "(consistent with R0 falsify runs 005 and 011)".** Correct for what it says, but run
   005 varies r ≤ 0 with X, Y in [0,1] and run 011 fixes r = 1/2; neither tests r ≤ 0 together
   with negative X, Y. The combined generality is carried by the ledger lemma and by R1-A's own
   run 025, not by the R0 runs.
8. **R1-B falsify table, "any s > 0".** Tested s values are eight fixed numbers plus boundary
   values, games up to 4×4. The "all s > 0" statement is the Lean theorem's; the table label is
   a label.
9. **Claims of each draft about the other's material** are all hedged correctly ("not checked by
   me", "as the tool reported it"). R1-B's "9 entries listed at the end" matches the ledger
   (5 from R1-A, 4 from R1-B). R1-A's "Five auxiliary lemmas are in the verified ledger" matches.
   No draft asserts the correctness of the other's proofs.

## 4. Conventions that differ between the drafts

- **Strictness.** (a) and all R1-B lemmas are non-strict (`≤ s`), with the strict split `s < r`
  on the side that mixes; (b) has strict hypothesis and strict conclusion; (c) strict. Each
  agrees with `problem.md`; the ledger excludes the non-strict variant of (b) (run 008). No
  mismatch.
- **Parameter range.** R1-A generalises downward in r (`r ≤ 1/2`, including r ≤ 0); R1-B
  generalises upward in s (all `s > 0`). `problem.md` defines K_s only for s ∈ (0, 1/2); for
  s ≥ 1/2 the R1-B lemmas are about the predicate `InKite`, not about a region the problem names.
- **Handling of an unused hypothesis.** R1-A drops them in the general lemma but keeps the
  unused `hr0` in `one_sub_div_pos` (verdicts/R1-A objection 1); R1-B drops `hs` in
  `kite_mixing_explicit` and discards two conjuncts by pattern. Inconsistent inside R1-A only.
- **Which bounds on payoffs/variables are used.** R1-A: upper bounds only. R1-B: both bounds of
  the matrix of the *non-mixing* player (C ≤ 1 and C ≥ 0 in the row case), none of the mixing
  player's matrix.
- **Imports / module style.** `WelfareCap.lean`: three narrow `Mathlib.Tactic.*` imports,
  `public section`. `Kite.lean`: `public import Mathlib.Tactic`, `@[expose] public section`.
  Both edited the shared `Main.lean` (one import line each beyond the `sorry` bodies); R1-A also
  edited `lean/Research.lean`. Disclosed by both; fingerprints unchanged.
- **What was put in the ledger.** R1-A: every lemma it states. R1-B: 4 of 21 theorems; the 17
  helpers are covered only as dependencies of audited declarations.

## 5. Which drafts I would accept

- **R1-A: accept.** L1–L5, (b), (c) hold; every hypothesis used is granted; the generalisation
  claim is backed by a ledger lemma. Corrections for reuse: §2.1 (cite the upper bounds),
  §3.6, §3.7.
- **R1-B: accept.** C0–C4 hold; (a) is proved as locked. Corrections for reuse: §3.2
  (one implication), §3.4 (noncomputable witness), §2.3 (update §7), and R0 disclosure 1 must
  accompany every statement of (a).
- **Not accepted as written:** the ledger's Excluded entry for run 030 (§3.1) and the
  `record.md` sentence on run 024 (§3.3). Both are outside the drafts and outside what I may edit.

## 6. Not verified by me

- No new `qed audit` or `qed falsify` run; the two counterexamples of run 030 I cite were
  recomputed by hand only.
- Fingerprint coverage of definition bodies: read in the tool source, not tested.
- The source paper: not available; nothing about fidelity to it is established by anyone.
- The cause of the transient build failures and the 04:01:13 / 04:05:20 audit runs quoted in the
  drafts.
