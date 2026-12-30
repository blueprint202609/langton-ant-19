#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean"
export LEAN_PATH="${PWD}${LEAN_PATH:+:$LEAN_PATH}"
LEAN=${LEAN:-lean}
"$LEAN" --version
for f in OddLayer CoarseStride StrideFour StrideFourControls RowContrast PhaseLaw EvenCertificates ReadCoupling CouplingCharge; do
  "$LEAN" --trust=0 -o "$f.olean" "$f.lean"
done
