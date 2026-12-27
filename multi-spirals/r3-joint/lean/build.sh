#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${1:-lean}
"$LEAN" --trust=0 CyclicCharge.lean
"$LEAN" --trust=0 StripSix.lean
