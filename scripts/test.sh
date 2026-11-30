#!/usr/bin/env bash
# Run the whole test suite. Lean-dependent tests are skipped when `lake` is absent.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:${QED_HOME:-$HOME/.qed}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
exec python3 -m unittest discover -s tests "$@"
