#!/usr/bin/env bash
# LEAN_BIN=/path/to/lean-4.33.0/bin ./build.sh        compile everything, print axioms, recheck
# JOBS=4 sets how many files are compiled at the same time (about 2 GB of memory each)
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${LEAN_BIN:+$LEAN_BIN:}$PATH"
lean --version | grep -F 'version 4.33.0'
ulimit -s unlimited 2>/dev/null || true
mkdir -p build logs; export LEAN_PATH="$PWD/build"
if grep -nE '\b(sorry|native_decide|axiom)\b' *.lean base/*.lean | grep -v 'no `native_decide`'; then echo 'forbidden word'; exit 1; fi
# one rule per file; the imports are the dependencies
mods=()
{ printf 'all:'; for f in base/*.lean *.lean; do m=$(basename "$f" .lean); [ "$m" = Audit ] || printf ' build/%s.olean' "$m"; done; echo
  for f in base/*.lean *.lean; do m=$(basename "$f" .lean); [ "$m" = Audit ] && continue
    printf 'build/%s.olean: %s' "$m" "$f"
    sed -nE 's/^import ([A-Za-z0-9]+).*/\1/p' "$f" | while read -r i; do printf ' build/%s.olean' "$i"; done
    printf '\n\tlean --trust=0 -j1 -s262144 -DElab.async=false -o $@ %s > logs/%s.log 2>&1\n\t@echo compiled %s\n' "$f" "$m" "$m"
  done; } > build/rules.mk
make -s -f build/rules.mk -j "${JOBS:-4}" all | tee logs/compiled.log
for f in base/*.lean *.lean; do m=$(basename "$f" .lean); [ "$m" = Audit ] || mods+=("$m"); done
echo "${#mods[@]} files compiled" | tee -a logs/compiled.log
lean --trust=0 -j1 -s262144 Audit.lean > logs/Audit.log
grep 'depends on axioms' logs/Audit.log | sed 's/.*axioms: //' | sort | uniq -c
# Check each module separately to avoid a large simultaneous import graph.
# All modules are still checked; any nonzero exit fails the build.
for m in "${mods[@]}"; do
  leanchecker "$m" || exit $?
  echo "$m leanchecker exit 0"
done 2>&1 | tee logs/leanchecker.log
echo "leanchecker exit 0" | tee -a logs/leanchecker.log
