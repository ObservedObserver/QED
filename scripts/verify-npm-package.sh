#!/usr/bin/env bash
# Exercise the published layout from an installation outside the checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
TMP=$(mktemp -d "${TMPDIR:-/tmp}/qed-npm.XXXXXXXX")
trap 'PATH=/usr/bin:/bin rm -rf "$TMP"' EXIT
export npm_config_cache="$TMP/npm-cache"

npm pack --pack-destination "$TMP" --json > "$TMP/pack.json"
TGZ=$(python3 -I - "$TMP" <<'PY'
import json
import sys
import tarfile
from pathlib import Path

tmp = Path(sys.argv[1])
package, = json.loads((tmp / "pack.json").read_text())
tgz = tmp / package["filename"]
required = {
    "bin/qed", "bin/qed.js", "src/qed/cli.py", "src/qed/lean/QedAudit.lean.tmpl",
    "src/qed/pylib/qed_falsify.py", "templates/lean-project/lakefile.toml",
    "templates/latex-arxiv/main.tex",
}
required.update(f"skills/qed-{skill}/SKILL.md" for skill in ("research", "setup", "paper"))
required.update(p.as_posix() for p in Path("templates/workspace").rglob(".gitkeep"))
with tarfile.open(tgz) as archive:
    if not archive.getmember("package/bin/qed").mode & 0o111:
        sys.exit("Packaged bin/qed is not executable")
    files = {m.name for m in archive if m.isfile()}
    missing = sorted(p for p in required if "package/" + p not in files)
    unwanted = [p for p in archive.getnames() if ".claude-plugin" in Path(p).parts or "__pycache__" in Path(p).parts or p.endswith((".pyc", ".pyo", ".pyd"))]
if missing or unwanted:
    sys.exit(f"Unexpected package contents: missing={missing}, unwanted={unwanted}")
print(tgz)
PY
)

npm install --no-audit --no-fund --prefix "$TMP/install" "$TGZ"
version=$(node -p 'require("./package.json").version')
mkdir "$TMP/work"
cd "$TMP/work"
qed="$TMP/install/node_modules/.bin/qed"
test "$("$TMP/install/node_modules/qed-agents/bin/qed" --version)" = "qed $version"
actual=$("$qed" --version)
if [ "$actual" != "qed $version" ]; then
  echo "Expected qed $version, got $actual" >&2
  exit 1
fi

check_json() {
  python3 -I -c 'import json, sys
report = json.load(sys.stdin)
'"$1"
}

"$qed" setup --dry-run --skip lean,python,latex,doctor --agents none --json | check_json 'assert report["ok"] is True, report'
"$qed" falsify --forall "n=range(1,15)" --claim "n*n >= 0" --json |
  check_json 'assert report["verdict"] == "no_counterexample", report'
rc=0
"$qed" falsify --forall "n=range(1,15)" --claim "sq(n) >= 0" --json > "$TMP/error.json" || rc=$?
if [ "$rc" -ne 2 ]; then
  echo "Expected falsify to exit 2 for an undefined function, got $rc" >&2
  exit 1
fi
check_json 'assert report["verdict"] == "error", report' < "$TMP/error.json"
"$qed" init "$TMP/work/proj" --problem "Packaged CLI smoke test" --json | check_json 'assert report["ok"] is True, report'
test -f proj/.math-research/problem.md
test -f proj/.math-research/lean/lakefile.toml
export HOME="$TMP/npx-home" QED_HOME="$TMP/npx-home/.qed" QED_BIN_DIR="$TMP/npx-home/.local/bin"
mkdir -p "$HOME" "$TMP/bootstrap-tools"
export QED_PYTHON
QED_PYTHON=$(command -v python3)
for tool in node npx; do
  ln -s "$(command -v "$tool")" "$TMP/bootstrap-tools/$tool"
done
PATH="$TMP/bootstrap-tools:/usr/bin:/bin" npx --yes --offline --package="$TGZ" -- qed setup --yes --skip lean,python,latex,doctor --agents none --json |
  check_json 'assert report["ok"], report'
rm -rf "$TMP/npm-cache" "$TGZ"

export PATH=/usr/bin:/bin
if command -v node >/dev/null; then
  # Some Linux distributions put node in /usr/bin. Expose only launcher tools.
  mkdir "$TMP/launcher-tools"
  for tool in bash dirname readlink; do
    ln -s "$(command -v "$tool")" "$TMP/launcher-tools/$tool"
  done
  export PATH="$TMP/launcher-tools"
fi
for launcher in "$QED_BIN_DIR/qed" "$QED_HOME/bin/qed"; do
  test "$("$launcher" --version)" = "qed $version"
  "$QED_PYTHON" -I -c 'import sys
from pathlib import Path
assert Path(sys.argv[1]).resolve(strict=True) == Path(sys.argv[2]).resolve(strict=True)' "$launcher" "$QED_HOME/app/bin/qed"
done
echo "npm package $version passed manifest, installed CLI, falsify, workspace and offline persistence checks."
