---
name: qed-paper
description: Turn a finished QED research workspace (.math-research/ with a Lean project that passes `qed audit`) into a self-contained arXiv-style LaTeX manuscript and PDF, with machine-generated axiom-audit appendix, dependency graph and disclosure block. Use when the user asks to write up, typeset, or produce a paper, report, preprint or PDF from Lean-verified results.
---

# QED paper

Requires QED CLI >= 0.2.0. Use `~/.qed/bin/qed` if `qed` is missing from PATH.
If the CLI is absent, use the `qed-setup` skill.

`qed paper` assembles the manuscript; you write the prose. Everything that asserts
*verification* is generated from the audit report, so the paper cannot claim more than the
machine checked.

## Steps

1. Build the paper only after `qed audit` returns `ACCEPTED` (exit 0) for the locked
   target. On `REJECTED` (exit 1), return to the failed check. If `leanchecker` is
   unavailable, crashes, times out, or exceeds its memory budget and no check failed,
   the verdict is `INCOMPLETE` (exit 2). Restore replay and rerun the audit before typesetting.
2. **Scaffold:** `qed paper init` creates `.math-research/paper/meta.json` and
   `paper/sections/NN-*.tex` with a stub for every locked theorem and ledger lemma.
3. **Write** (replace every `TODO(qed)` marker):
   - `meta.json`: `title`, `authors`, `date`. Authorship is the user's call — ask; do not
     invent human authors.
   - `00-abstract.tex`: what is proved and that it is Lean-verified. No `\section`.
   - `10-introduction.tex`: the problem as given (`.math-research/problem.md`), context and prior work
     (`.math-research/briefings/literature.md`), the result, where the difficulty was.
   - `20-preliminaries.tex`: notation and definitions, matching the Lean definitions.
   - `30-results.tex`: statements and rigorous natural-language proofs.
   - `40-discussion.tex`: limits, and the routes that failed and why (`.math-research/record.md`).
     Refuted conjectures logged by `qed falsify --label` are tabulated automatically.
4. **Build:** `qed paper build` → `paper/paper.pdf` and `paper/paper.tex`.
   It re-runs the audit, then typesets. On failure it prints the stage and what to fix;
   `--json` gives `errors[]` with file, line, message. Fix the section file and rebuild until
   it succeeds. Line numbers of LaTeX errors refer to `paper/build/main.tex`.
5. **Check the PDF** yourself (open or render it): no blank glyphs where Lean symbols should
   be, no formulas running into the margin, every badge next to the right statement.
6. **Final consistency pass** (the paper verifier): re-read each natural-language statement
   against the Lean statement printed below it. If the prose claims more than the Lean
   theorem (a dropped hypothesis, a stronger constant, "for all n" where Lean has n ≥ 4),
   fix the prose — never the locked statement.

## Marking statements

Every `theorem`, `lemma`, `proposition` and `corollary` must carry exactly one marker, or the
build refuses:

```latex
\begin{theorem}[Welfare cap]\leanref{Research.welfare_cap}
  ... ordinary mathematical statement ...
\end{theorem}
\leanstatement{Research.welfare_cap}   % prints the Lean statement from the audit report

\begin{proposition}\unverified
  ... a claim that was NOT formalized; rests on the prose proof only ...
\end{proposition}
```

- `\leanref{Name}` is allowed only for a theorem that exists in the Lean project and passed
  the audit; the build fails otherwise. The name must be fully qualified.
- `\unverified` is not a blemish to hide. A remark or a generalization you did not formalize
  must be marked this way.
- `\lean{Name}` typesets a Lean identifier inline. Use `leancode` (a verbatim environment) for
  Lean snippets you quote by hand.

## What is generated for you (do not write these by hand)

- the disclosure block under the abstract (AI assistance, what was machine-checked, toolchain
  and Mathlib versions, not peer reviewed) — it cannot be removed or reworded;
- Appendix A: audit check table, each theorem's Lean statement, lock status, and the raw
  `#print axioms` output;
- the dependency graph of the project's theorems;
- the table of numerical experiments from `falsify/*.json`;
- the full audited Lean sources (disable with `"include_lean_sources": false` in `meta.json`).

## Writing standard

- Write for a mathematician who knows nothing about the run that produced the result: define
  everything, state every hypothesis, prove every step in prose.
- Do not describe the natural-language proof as verified. The Lean proof is verified; the
  prose is an explanation of it.
- No inflated claims ("novel", "breakthrough") unless the literature review supports them
  with citations. State plainly when a result is a formalization of a known lemma.
- Engine is XeTeX (tectonic): Unicode in `leancode` is fine; in prose use LaTeX math.
