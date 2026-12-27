#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${1:-lean}
LEAN=$(command -v "$LEAN")
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
cp *.lean "$BUILD/"
cd "$BUILD"
export LEAN_PATH=.
"$LEAN" --trust=0 -o FoldCore.olean FoldCore.lean
"$LEAN" --trust=0 -o OrbitEquivalence.olean OrbitEquivalence.lean
