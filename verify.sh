#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

echo "== checking that Challenge.lean copies the definitions word for word and states what Solution.lean proves (scripts/check_statements.py)"
python3 -I -B scripts/check_statements.py

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== elaborating Challenge.lean (exactly eleven deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
cat "$tmp/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Challenge.lean did not elaborate (exit $rc)"; exit 1; }
n_sorry="$(grep -cE "declaration uses .sorry." "$tmp/challenge.log" || true)"
[ "$n_sorry" -eq 11 ] || { echo "FAIL: expected 11 sorry warnings in Challenge.lean, found $n_sorry"; exit 1; }
if grep -E "error|warning" "$tmp/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  echo "FAIL: unexpected diagnostics in Challenge.lean"
  exit 1
fi
echo "PASS: Challenge.lean elaborates with exactly the eleven statement holes"

echo "== building the proof modules and Solution (single-threaded)"
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Pinned Witnesses Family699 Center699 Bridge
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Solution

echo "== running Lean 4 gate (source scan, build, pinned packages, leanchecker kernel replay, out-of-band axiom audit of the eleven public and eleven backing theorems)"
python3 -B scripts/lean_gate.py \
  --root "$PWD" \
  --module Pinned \
  --module Witnesses \
  --module Family699 \
  --module Center699 \
  --module Bridge \
  --module Solution \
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
  --theorem Farm699.variant_reduction \
  --theorem Farm699.family_thm \
  --theorem Farm699.familyThree_thm \
  --theorem Farm699.familyAll_thm \
  --theorem Farm699.center_thm \
  --theorem Farm699.offFour_thm \
  --theorem Farm699.centerAll_thm \
  --theorem Farm699.split_thm \
  --theorem Farm699.goal_bridge_thm \
  --theorem Farm699.covered_case_thm \
  --theorem Farm699.exact_reduction_thm \
  --theorem Farm699.variant_reduction_thm

echo "RESULT: PASS"
