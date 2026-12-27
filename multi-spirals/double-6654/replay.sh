#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py --emit
python3 regenerate_masks.py
cmp ConcreteMasks.lean ConcreteMasks.regenerated.lean
g++ -std=c++17 -O3 verify.cpp -o verify
./verify
