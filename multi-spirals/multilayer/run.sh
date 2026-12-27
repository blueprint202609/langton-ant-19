#!/usr/bin/env bash
# Reproduce exact checks and local positive controls; no network.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
LEAN=${1:-lean}
LEAN=$(command -v "$LEAN")
"$LEAN" --version
(cd "$ROOT"; sha256sum --quiet -c SHA256SUMS)
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
cp -r "$ROOT/inputs/." "$BUILD/"
(cd "$BUILD"
 python3 "$ROOT/checks/audit_strip.py" strip-automaton.json
 python3 strip_automaton.py
 python3 charges.py
 sha256sum -c expected-profiles.sha256
 python3 "$ROOT/checks/audit_dual.py" .
 python3 dual_check.py
 python3 cornerlocal.py
 python3 parity_interface.py
 python3 multi_control.py
)
mkdir "$BUILD/lean"; cp "$ROOT"/lean/*.lean "$BUILD/lean/"
(cd "$BUILD/lean"
 export LEAN_PATH=.
 for x in Charge StripCertificate Suffix LastCharge StripGeometry; do
    echo "=== $x.lean ==="
    "$LEAN" --trust=0 -o "$x.olean" "$x.lean"
 done
)
