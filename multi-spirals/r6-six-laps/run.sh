#!/usr/bin/env bash
# Check the six-lap spiral from the list of black cells alone. Needs g++, python3, numpy, xz.
# Usage: bash run.sh [generations compared step by step, default 4700; at least 4700]
# The corner zones are not apart before about generation 4,604, so a shorter comparison cannot complete the proof.
set -euo pipefail
N="${1:-4700}"; [ "$N" -ge 4700 ] || { echo "at least 4700 generations are needed"; exit 1; }
here="$(cd "$(dirname "$0")" && pwd)"; work="$(mktemp -d)"; cp "$here"/check/*.cpp "$here"/check/*.py "$work"; cd "$work"
xzcat "$here/R6-initial-black-cells.txt.xz" > cells.txt
g++ -O3 -march=native -o ant ant.cpp
./ant cells.txt 0 0 0 14000000 first.bits
python3 formula.py
cmp formula.txt "$here/check/formula.txt" && echo "formula identical to check/formula.txt"
./ant cells.txt 0 0 0 0 - formula.txt "$N" board.i32
python3 prove.py "$N" board.i32 | tee prove.out
python3 laps.py "$N" board.i32
echo "work files: $work"
grep -q "^RESULT the ant follows the formula for every generation" prove.out
