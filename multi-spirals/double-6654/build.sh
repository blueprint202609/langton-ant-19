#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${LEAN_BIN:+$LEAN_BIN:}$PATH" LEAN_PATH="$PWD/build"
mkdir -p build logs
lean --version | grep -F 'version 4.35.0'
ulimit -s unlimited 2>/dev/null || true
for f in FoldCore Words RowReplay FoldMasks SplitGeometry ConcreteMasks CompactConditional TestSmall; do
  lean --trust=0 -j1 -s262144 -o "build/$f.olean" "$f.lean" >"logs/$f.log" 2>&1
  echo "compiled $f"
done
if grep -F 'sorryAx' logs/*.log; then echo "Unexpected axiom"; exit 1; fi
# Stock independent checker; one module per process.
for f in FoldCore Words RowReplay FoldMasks SplitGeometry ConcreteMasks CompactConditional TestSmall; do
  leanchecker "$f"
  echo "leanchecker $f OK"
done
