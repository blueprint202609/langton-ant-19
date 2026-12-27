#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
g++ -std=c++17 -O2 verify_connection.cpp -o "$OUT/verify_connection"
for d in original-width new-width nonidentity-cycle shorter-graph-cycle width-family-m{2,3,4}; do
 echo "=== $d ==="
 python3 verify_connection.py "$d"
 "$OUT/verify_connection" "$d"
done
