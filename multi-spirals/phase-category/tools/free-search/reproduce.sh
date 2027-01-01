#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mode="${1:-recorded}"
work="$(mktemp -d)"
echo "Working directory: $work"
cp "$here"/{joint33.cpp,bd17.hpp,follow.py,rec.py,mergeroots.py,core-trail.txt,swap-three-west-followers.json} "$work/"
cp -r "$here/trails" "$work/"
cd "$work"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-3}"
g++ -O3 -march=native -fopenmp -std=c++17 -w -o joint33 joint33.cpp
count() {
  local output
  output="$(python3 mergeroots.py "$1" "$2")"
  echo "$output"
  [[ "$output" == *"trails [$3]" ]] || { echo "Count mismatch; not a reproduced result" >&2; return 1; }
}
if [[ "$mode" == recorded ]]; then
  count trails/c17 c.recorded 1180
  count trails/d17 d.recorded 1288
  count trails/ee17 ee.recorded 74
  python3 follow.py 3
  exit 0
fi
if [[ "$mode" != full ]]; then echo "Usage: $0 [recorded|full]" >&2; exit 2; fi
# New generation of the three output sets using the windows recorded in
# trails/c17, d17, ee17. Counts are compared, not assumed.
# Exceeding a capacity, failing to find a meet, or missing an output file
# is conservatively UNKNOWN here; no negative result is certified.
cap="${CAP:-300000000}"
stage() {
  local name="$1" right="$2" left="$3" expected="$4" prior="${5:-}"
  mkdir -p "$name.layers"
  rm -f "$name.out" "$name.out.1"
  if [[ -n "$prior" ]]; then
    export LOADD="$prior"
  else
    unset LOADD
  fi
  if ! VB=1 EN=W EX=W TV=17 SAVE="$name.out" LAYDIR="$name.layers" \
      ./joint33 1 "$right" "$left" 23,13 "$cap" < core-trail.txt 2>&1 | tee "$name.log"; then
    echo "UNKNOWN: $name failed or hit a limit" >&2; return 2
  fi
  if ! grep -qx 'ALL 1 lanes cross' "$name.log" || [[ ! -s "$name.out" ]]; then
    echo "UNKNOWN: $name did not complete a positive output set" >&2; return 2
  fi
  count "$name.out" "$name.merged" "$expected"
  python3 mergeroots.py "trails/$name" "$name.reference"
  cmp "$name.merged" "$name.reference" || { echo "Output automaton differs; inspect before claiming reproduction" >&2; return 1; }
}
stage c17 11 25 1180
stage d17 0 6 1288 c17.merged
stage ee17 0 6 74 d17.merged
unset LOADD
python3 follow.py 3
