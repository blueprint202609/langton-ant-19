#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mode="${1:-default}"
if [[ "$mode" == lane-laws ]]; then
  bash "$here/lean/lane-laws/build.sh"
  exit 0
fi
if [[ "$mode" == free-search ]]; then
  bash "$here/tools/free-search/reproduce.sh" recorded
  exit 0
fi
if [[ "$mode" == r5 ]]; then
  work="$(mktemp -d)"
  r5="$here/../r5-five-laps"
  xzcat "$r5/R5-initial-black-cells.txt.xz" > "$work/cells.txt"
  g++ -O3 -std=c++17 "$here/tools/independent_r5.cpp" -o "$work/independent_r5"
  "$work/independent_r5" "$work/cells.txt" "$r5/check/formula.txt" 200
  echo "work files: $work"
  exit 0
fi
work="$(mktemp -d)"
cp "$here"/tools/*.{py,cpp} "$work/"
cp "$here"/examples/* "$work/"
python3 - "$here/data" "$work" <<'PY'
from pathlib import Path
import sys,gzip,base64,shutil
for p in Path(sys.argv[1]).iterdir():
    q=Path(sys.argv[2],p.name.removesuffix('.gz.b64'))
    if p.name.endswith('.gz.b64'):q.write_bytes(gzip.decompress(base64.b64decode(p.read_bytes())))
    else:shutil.copyfile(p,q)
PY
cd "$work"
echo "work files: $work"
if [[ "$mode" == advanced ]]; then
  export R5_CATALOG=R5-catalog-D98-expanded.json R5_MIN_GENERATORS=R5-phase2-D98-expanded-min-trie.json
  export PIN=0123 POUT=0123 CAP=300000 OUT=literal-pair-fresh.json
  python3 R5_exact_literal_pair_macro.py R5-literal-pair-control-input.json
  exit 0
fi
python3 phase_category.py
python3 trail_relation.py
python3 charge_characters.py
python3 R5_frontier_category.py 15000
python3 R5_frontier_verify_independent.py
if command -v "${LEAN:-lean}" >/dev/null; then
  "${LEAN:-lean}" --version
  for f in "$here"/lean/*.lean; do
    echo "Lean: $(basename "$f")"
    "${LEAN:-lean}" --trust=0 -s 200000 "$f"
  done
  bash "$here/lean/lane-laws/build.sh"
else
  echo "Lean missing: skipping formal source recheck. Install Lean 4.9.0 or set LEAN."
fi
