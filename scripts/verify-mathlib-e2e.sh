#!/usr/bin/env bash
# Verify the research and paper workflows against the shared Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
repo=$PWD
export PATH="$HOME/.elan/bin:${QED_HOME:-$HOME/.qed}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
QED_BIN=$(command -v "${QED_BIN:-./bin/qed}")
case "$QED_BIN" in
  /*) ;;
  *) QED_BIN="$repo/$QED_BIN" ;;
esac
TMP=$(mktemp -d "${TMPDIR:-/tmp}/qed-mathlib.XXXXXXXX")
trap 'rm -rf "$TMP"' EXIT

# Each caller supplies Python assertions over the command's JSON on stdin.
check_json() {
  python3 -I -c 'import json, sys
from pathlib import Path
report = json.load(sys.stdin)
'"$1"
}

check_ledger() {
  check_json 'assert report["ok"] is True and report["changed_statements"] == [], report'
}

check_audit() {
  local check_legacy=${1:-}
  check_json 'expected = {"build", "source_scan", "kernel_sorry", "axioms", "statement_integrity", "kernel_replay"}
checks = report["checks"]
assert report["verdict"] == "ACCEPTED", checks
assert len(checks) == len(expected) and {c["id"] for c in checks if c["status"] == "pass"} == expected, checks
'"$check_legacy"
}

echo "Checking Mathlib and the Lean axiom audit"
base=${QED_LEAN_BASE:-${QED_HOME:-$HOME/.qed}/lean-base}
mathlib="$base/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib"
has_unicode_latex() {
  command -v tectonic >/dev/null || { command -v latexmk >/dev/null && command -v xelatex >/dev/null; }
}
if [ ! -f "$mathlib/Tactic.olean" ] || [ ! -f "$mathlib/Tactic/Ring.olean" ] ||
   [ ! -x "${QED_HOME:-$HOME/.qed}/venv/bin/python" ] || ! has_unicode_latex; then
  "$QED_BIN" setup --skip agents,cli --mathlib-modules "Mathlib.Tactic"
fi
"$QED_BIN" doctor --json | check_json 'passed = {c["id"] for c in report["checks"] if c["ok"]}
assert report["ok"] is True and {"lean:mathlib_build", "lean:axiom_audit"} <= passed, report'

echo "Checking a fresh Mathlib workspace"
problem="For every real x and y, (x + y)^2 = x^2 + 2xy + y^2 and x < y implies x < (x + y)/2."
"$QED_BIN" init "$TMP/mathlib-ws" --problem "$problem" --json |
  check_json 'assert report["ok"] is True and report["packages_linked"] is True, report'
cd "$TMP/mathlib-ws/.math-research"
cat > "$TMP/statement.lean" <<'LEAN'
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

lemma Research.sq_expand (x y : ℝ) : (x + y)^2 = x^2 + 2*x*y + y^2 := by
  ring

theorem Research.smoke_midpoint (x y : ℝ) :
    (x + y)^2 = x^2 + 2*x*y + y^2 ∧ (x < y → x < (x + y)/2) := by
LEAN
main=lean/Research/Main.lean
cp "$TMP/statement.lean" "$main"
echo '  sorry' >> "$main"
"$QED_BIN" lock --project lean -t Research.smoke_midpoint

domain=(--forall "x=range(-5,6)" --forall "y=range(-5,6)" --where "x < y")
"$QED_BIN" falsify "${domain[@]}" --claim "x < (x + y) / 2" --label "midpoint check" --json |
  check_json 'assert report["verdict"] == "no_counterexample", report'
neighbor="x < (x + y) / 3"
rc=0
"$QED_BIN" falsify "${domain[@]}" --claim "$neighbor" --label "false neighbor" --json > "$TMP/neighbor.json" || rc=$?
if [ "$rc" -ne 1 ]; then
  echo "Expected falsify to exit 1 for the false neighbor, got $rc" >&2
  exit 1
fi
evidence=$(check_json 'assert report["verdict"] == "counterexample_found", report
print(report["logged_to"])' < "$TMP/neighbor.json")
"$QED_BIN" ledger exclude --claim "$neighbor" --evidence "$evidence"

cp "$TMP/statement.lean" "$main"
cat >> "$main" <<'LEAN'
  refine ⟨Research.sq_expand x y, ?_⟩
  intro h
  linarith
LEAN
"$QED_BIN" ledger add -t Research.sq_expand --note "ring expansion"
"$QED_BIN" ledger verify --json | check_ledger
"$QED_BIN" audit --project lean --report-dir verdicts/final --json | check_audit

echo "Building the paper and checking saved audit reuse"
"$QED_BIN" paper init
cat > paper/meta.json <<'JSON'
{"title": "A square expansion and a midpoint inequality", "authors": ["QED"], "date": ""}
JSON
sections=paper/sections
echo 'We verify a square expansion and a midpoint inequality over the reals in Lean.' > "$sections/00-abstract.tex"
echo '\section{Introduction} We study the square of a sum and the midpoint of an interval.' > "$sections/10-introduction.tex"
echo '\section{Preliminaries} Throughout, $x$ and $y$ are real numbers.' > "$sections/20-preliminaries.tex"
cat > "$sections/30-results.tex" <<'TEX'
\section{Results}
\begin{lemma}\leanref{Research.sq_expand}
For every $x,y$, $(x+y)^2=x^2+2xy+y^2$.
\end{lemma}
\begin{proof}Expand the product and collect the two mixed terms.\end{proof}
\begin{theorem}\leanref{Research.smoke_midpoint}
The expansion holds for every $x,y$, and if $x<y$ then $x<(x+y)/2$.
\end{theorem}
\begin{proof}Apply the lemma. Adding $x$ to both sides of $x<y$ gives $2x<x+y$,
and dividing by two gives the inequality.\end{proof}
TEX
echo '\section{Discussion} The divisor matters. At $x=1$ and $y=2$, $(x+y)/3=x$.' > "$sections/40-discussion.tex"
"$QED_BIN" paper build --json | check_json 'assert report["ok"] is True, report
assert Path(report["pdf"]).stat().st_size > 10 * 1024, report'
cp paper/audit/audit.json "$TMP/paper-audit.json"
echo 'The midpoint lies strictly above the lower endpoint of a nonempty open interval.' >> "$sections/10-introduction.tex"
"$QED_BIN" paper build --no-audit --json | check_json 'assert report["ok"] is True, report'
cmp "$TMP/paper-audit.json" paper/audit/audit.json

echo "Rechecking the archived kite lemma locks and ledger"
# Copy the historical sources without carrying over local Lake build outputs or links.
python3 -I - "$repo/examples/kite-lemma/qed-run" "$TMP/kite" <<'PY'
import shutil
import sys
shutil.copytree(sys.argv[1], sys.argv[2], symlinks=True, ignore=shutil.ignore_patterns(".lake"))
PY
"$QED_BIN" link "$TMP/kite/lean"
"$QED_BIN" link "$TMP/kite/lean"
"$QED_BIN" audit --project "$TMP/kite/lean" --json |
  check_audit 'assert report["targets"] and all(t["legacy_lock_matched"] is True for t in report["targets"]), report["targets"]'
"$QED_BIN" ledger verify --workspace "$TMP/kite" --json | check_ledger
echo "Mathlib verification passed for the fresh workspace, paper rebuild and historical kite lemma."
