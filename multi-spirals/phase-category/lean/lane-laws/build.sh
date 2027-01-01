#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
lean_bin="$(command -v "${LEAN:-lean}")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$here"/*.lean "$work/"
cd "$work"
export LEAN_PATH="$work"
"$lean_bin" --version
for module in GuardedColumn ColumnCertificate CyclicRun FrozenGap PhysicalParity CyclicStripTheorem DefectCharge BundlePortParity; do
  echo "=== $module ==="
  "$lean_bin" --trust=0 -s 200000 -o "$module.olean" "$module.lean"
  echo "PASS $module"
done
