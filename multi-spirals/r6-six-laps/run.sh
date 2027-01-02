#!/usr/bin/env bash
# Check the six-lap spiral from the list of black cells alone. Needs g++, python3, numpy, xz.
# Usage: bash run.sh [generations compared step by step, default 50; at least 45]
# The zones of the four corners overlap at first. prove.py asks for free strips of more than 40 cells, which exist from 45 generations on.
set -euo pipefail
N="${1:-50}"; [ "$N" -ge 45 ] || { echo "at least 45 generations are needed"; exit 1; }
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
