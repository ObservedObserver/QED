#!/usr/bin/env bash
# Run the suite. Pass --strict first to require Lean, npm and a Unicode LaTeX engine.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:${QED_HOME:-$HOME/.qed}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
if [ "${1:-}" = "--strict" ]; then
  export QED_STRICT_TESTS=1
  shift
fi
exec python3 -m unittest discover -s tests "$@"
