# Standing instructions

Maintained by the process advisor at the end of each round. Process only — no
mathematical opinions, no "this direction looks promising". Every prover and
verifier reads this file before starting.

## For provers

- Search before you cite: confirm every Mathlib name with `qed search --check` before relying on it.
- Test before you prove: run `qed falsify` on any new claim, strengthened bound or intermediate lemma.
- Concurrent `qed audit` / `qed ledger add` runs in one project produced refusals on unchanged sources (`✗ build`, `missing_import` for a wiped `.olean`) and one lost ledger write — run one `qed` build-type command at a time, never start one while another `qed audit|ledger` process is alive, and after every `ledger +=` line open `verified_ledger.md` and confirm the entry is there — first seen in R1.
- A refusal was retried without keeping its raw output, so its cause could only be guessed — before retrying any `REFUSED` / `✗` result, save the raw tool output to a file and cite the path; write a cause only with that evidence, otherwise write "cause not diagnosed" — first seen in R1.
- The audit run quoted in an attempt predated later ledger admissions and the other prover's edits — make `qed audit --json` the last action before writing the attempt and quote that run (timestamp, checks, full diagnostics list copied from the JSON, not a selection) — first seen in R1.
- Two provers edited the same files (`Main.lean`, `Research.lean`) and went beyond "replace the `sorry` body" — re-read a shared file immediately before editing it, touch only your own target body plus the import line you need, and list every such edit under its own heading in the attempt — first seen in R1.
- Prose and docstrings said "equivalence", "exactly when", "needed" where the Lean lemma is one implication or one particular proof — write "used in this proof" for hypotheses; write "iff"/"needed"/"exact" only next to the name of a ledger lemma or an exact counterexample that says so; treat docstrings as prose and check them the same way — first seen in R1.
- An auxiliary lemma was admitted to the ledger with a hypothesis its proof does not use (the linter does not flag it when a closing tactic consumes the whole context) — before `qed ledger add`, compare each binder of the lemma with the hypotheses the prose argument actually uses and either drop the extra one or state in the attempt that it is deliberate — first seen in R1.
- A name confirmed by `qed search --check` still failed with `unknown_identifier` because its module was outside the file's imports — when checking a name, record the import path the tool prints and confirm it is in the import closure of the file that uses it — first seen in R1.
- A lemma was left unfalsified because an earlier run on a similar statement existed, and a run label claimed a wider domain than the script sampled — falsify each lemma in the form it is stated in the attempt or mark it "not falsified" explicitly; put the sampled domain, not the claimed one, in the `--label` — first seen in R1.
- Compiler failures were met in a scratch copy and reported only as a list — keep doing the scratch-copy step (it kept the shared project building), and for each failure record category, failing line and residual goal in the attempt so the same failure is recognisable next round — first seen in R1.

## For verifiers

- Assume every step is wrong until justified and every cited lemma misquoted until checked.
- An exclusion was recorded in the ledger with a claim text whose formula is not the one its counterexample violates — before recording an exclusion, copy the formula from `Defs.lean` (not from memory or from an ordinal like "third") and evaluate the claim text literally on the listed counterexample — first seen in R1.
- A verdict stated which hypotheses are "genuinely used" without saying which run shows it and on which side of the bound; a later ledger lemma contradicted it and neither single-draft verifier noticed — for every "used"/"unused" statement cite the run or lemma and the exact hypothesis; when judging a draft, diff its list of used and unused hypotheses against every earlier verdict and report disagreements — first seen in R0 (caught in R1 cross-verification).
- One verifier listed a tool property as "not verified" while the other relied on it silently — end every verdict with a "Not verified by me" section, and at the start of a verdict read the same section of the other verdicts of the round and either close those items or repeat them — first seen in R1.
- Steps the attempt had not falsified, and the non-vacuity of a new statement, were only tested because the verifier wrote its own script — for every item the attempt marks "not falsified"/"not done" and for every newly introduced definition or statement, run your own `qed falsify` and your own `qed audit`; never reuse the attempt's runs as your evidence — first seen in R1.
- A verifier re-derived a step correctly but did not check the attempt's sentence about where a hypothesis enters, so a misattribution passed — check each "this is where hypothesis H is used" sentence against the Lean term, separately from checking the step — first seen in R1.
- Fidelity was checked against `problem.md` only, the source paper being unavailable, and later documents repeated the source attribution without the caveat — name in every verdict the document fidelity was checked against, and carry an "unverified against the source" flag into any text that cites the source — first seen in R0.
- Statements that depend on definitions written by the prover outside the locked definitions file were reviewed by one verifier only — when a ledger candidate mentions a definition that is not in the locked file, read the definition body in full and say so in the verdict, listing the definitions read — first seen in R1.

## Recurring failure patterns

<!-- Added across rounds: "pattern — how to avoid it — first seen in R<n>". -->
- Build-directory race: 6 `✗ build` refusals, 1 `missing_import`, 1 lost ledger update across two provers, all on unchanged sources — serialize all `qed audit` / `qed ledger add` calls (the tool now takes a file lock; do not bypass it, and treat any refusal on unchanged sources as an incident to log with raw output, not something to retry silently) — first seen in R1.
- `record.md` carried "Outcome: accepted … prose verdict: verdicts/R1-*.md" with a modification time earlier than the verdict files it names — write "Outcome: pending verification" until the verdict file exists, and fill in the outcome only after reading it — first seen in R1.
- Sampled "no counterexample" results were restated in the record as facts — every note in `record.md` and every ledger note names its evidence class: Lean-audited, exact counterexample, or sampled no-counterexample (with the number of cases) — first seen in R0.
- Results were cited through audit runs quoted inside attempts, whose timestamps overlap other runs and cannot be confirmed — cite locked targets only through `verdicts/final/audit.md` and auxiliary lemmas only through the ledger; the locked targets are not ledger entries, so do not describe them as "in the ledger" — first seen in R1.
- Linter warnings fall into audit category `other` and two attempts reported different counts for the same build — copy the diagnostics list verbatim from the audit JSON and state which entries belong to another prover's target — first seen in R1.
- External lookups failed (`qed lit`: HTTP 429 and "no results"; the source paper was never retrieved) and were handled by marking items "unverified" — keep that marking, retry once after a pause, log query and error text, and never upgrade an "unverified" item in a later document without a new successful tool call — first seen in R0.
- Mathlib deprecations surfaced during name checks and shaped the definitions — record every deprecation warning printed by `qed search --check` in the attempt, with the replacement name the tool suggests — first seen in R0.
- Corrections found by a cross-reader concern files a verifier may not edit (ledger, record) — put such findings under a heading "Needs orchestrator action" in the verdict so they are not lost among objections that require no change — first seen in R1.
