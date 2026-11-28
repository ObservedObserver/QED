# QED

**Math Research Anything — A local multi-agent harness combining Cogentic-style proof discovery, Lean 4 formal verification, and automated LaTeX paper generation for coding agents.**

> *Status: Early Development (v0.1 in progress)*

`QED` equips coding agents (Claude Code, Codex, Antigravity, Cursor, and any bash-capable agent) with the local infrastructure, verification guardrails, and structured workflows required for machine-checked mathematical research—without requiring manual Lean/Mathlib setup or domain-specific prompt engineering.

## Planned Modules

- **One-Command Setup (`qed setup` & `qed doctor`)** — Detects installed coding agents, configures skills safely, bootstraps Lean 4 + Mathlib precompiled caches, and verifies the local toolchain.
- **Proof-Discovery Workflow (`SKILL.md`)** — Disk-backed multi-agent loop inspired by Google Research's *Cogentic* (`arXiv:2609.40324v2`): parallel proving, adversarial verification, failed-attempt records, and an isolated verified lemma ledger.
- **Research Toolbox (`qed falsify`, `qed search`, `qed lit`)** — Python/SymPy counterexample probing before proving, Mathlib theorem/API search, and lightweight arXiv literature retrieval.
- **Zero-Cheating Lean Auditor (`qed audit`)** — Enforces clean `lake build`, zero `sorryAx`, strict `#print axioms` checks, statement integrity locking, and normalized compiler error classification.
- **Paper Compiler (`qed paper`)** — Compiles verified Lean theorem trees, dependency structures, natural-language exposition, and axiom audit reports into arXiv-style LaTeX PDFs.

## License

See [LICENSE](LICENSE).
