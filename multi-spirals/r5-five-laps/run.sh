#!/usr/bin/env bash
# Check the five-lap spiral from the list of black cells alone. Needs g++, python3, numpy, xz.
# Usage: bash run.sh [generations for the step-by-step comparison, default 200]
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; work="$(mktemp -d)"; cp "$here"/check/*.cpp "$here"/check/*.py "$work"; cd "$work"
xzcat "$here/R5-initial-black-cells.txt.xz" > cells.txt
g++ -O3 -march=native -o ant ant.cpp
python3 -c "import numpy as np; np.save('cells.npy', np.loadtxt('cells.txt', skiprows=1, dtype=np.int32))"
./ant cells.txt 0 0 1 28260000 g6.bits
python3 formula.py
cmp formula.txt "$here/check/formula.txt" && echo "formula identical to check/formula.txt"
./ant cells.txt 0 0 1 0 - formula.txt "${1:-200}"
python3 prove.py
python3 laps.py
echo "work files: $work"
