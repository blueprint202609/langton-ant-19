#!/usr/bin/env bash
# Compile ../Langton19.lean and the modules of this folder with --trust=0, then replay each with leanchecker.
# `lean` and `leanchecker` of Lean 4.33.0 must be on the PATH.  Output goes to build/ and logs/.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.33.0'
export LEAN_PATH="$PWD/build"
ulimit -s unlimited
mkdir -p build logs
modules=(Langton19 BridgeCore Decoder Highway Spiral Cut Tail North NEEvents Shared FiniteBoard Translation RoutingInterface RouteCertificate RouteSamples)
for m in "${modules[@]}"; do
  root=. ; [ "$m" = Langton19 ] && root=..
  lean -R "$root" --trust=0 -j1 -s262144 -o "build/$m.olean" "$root/$m.lean" >"logs/$m.log" 2>&1 || { cat "logs/$m.log"; exit 1; }
  leanchecker "$m" >"logs/$m.check.log" 2>&1 || { cat "logs/$m.check.log"; exit 1; }
  echo "ok $m"
done
lean --trust=0 -j1 -s262144 Audit.lean | tee logs/Audit.log
