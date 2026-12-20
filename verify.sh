#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

python3 scripts/lean_gate.py \
  --root . \
  --module Pinned \
  --module Witnesses \
  --module Family699 \
  --module Center699 \
  --module Bridge \
  --theorem Farm699.family \
  --theorem Farm699.familyThree \
  --theorem Farm699.familyAll \
  --theorem Farm699.center \
  --theorem Farm699.offFour \
  --theorem Farm699.centerAll \
  --theorem Farm699.split \
  --theorem Farm699.goal_bridge \
  --theorem Farm699.covered_case \
  --theorem Farm699.exact_reduction \
  --theorem Farm699.variant_reduction
