#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
"$LEAN" --version
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
ulimit -s unlimited
for mod in FoldCore DirectCore Certificate Consequences Bridge11 SevenFlips TenCore TenCells; do
    "$LEAN" --trust=0 -j1 -s262144 -o "$mod.olean" "$mod.lean"
done
