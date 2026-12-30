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

echo "== elaborating Challenge.lean (exactly 58 deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
cat "$tmp/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Challenge.lean did not elaborate (exit $rc)"; exit 1; }
n_sorry="$(grep -cE "declaration uses .sorry." "$tmp/challenge.log" || true)"
[ "$n_sorry" -eq 58 ] || { echo "FAIL: expected 58 sorry warnings in Challenge.lean, found $n_sorry"; exit 1; }
if grep -E "error|warning" "$tmp/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  echo "FAIL: unexpected diagnostics in Challenge.lean"
  exit 1
fi
echo "PASS: Challenge.lean elaborates with exactly the 58 statement holes"

echo "== building the proof modules and Solution (single-threaded)"
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Pinned Witnesses Family699 Center699 Bridge Uniform I3Families GapLaws RowFamilies UniformGap RoughRows
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Solution

echo "== running Lean 4 gate (source scan, build, pinned packages, leanchecker kernel replay, out-of-band axiom audit of the 58 public and 58 backing theorems)"
python3 -B scripts/lean_gate.py \
  --root "$PWD" \
  --module Pinned \
  --module Witnesses \
  --module Family699 \
  --module Center699 \
  --module Bridge \
  --module Uniform \
  --module I3Families \
  --module GapLaws \
  --module RowFamilies \
  --module UniformGap \
  --module RoughRows \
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
  --theorem Farm699.shape_dvd \
  --theorem Farm699.coprime_dvd_choose \
  --theorem Farm699.large_divisor_family \
  --theorem Farm699.strict_large_divisor \
  --theorem Farm699.prime_power_family \
  --theorem Farm699.lucas_witness \
  --theorem Farm699.radical_family \
  --theorem Farm699.squarefree_family \
  --theorem Farm699.three_power_row \
  --theorem Farm699.prime_power_row \
  --theorem Farm699.odd_part_row \
  --theorem Farm699.off_sixteen \
  --theorem Farm699.covered_more \
  --theorem Farm699.odd_part_gap_law \
  --theorem Farm699.even_gap_law \
  --theorem Farm699.half_gap_law \
  --theorem Farm699.half_prime_power_row \
  --theorem Farm699.three_prime_power_row \
  --theorem Farm699.covered_r4 \
  --theorem Farm699.half_c_identity \
  --theorem Farm699.odd_c_identity_plus \
  --theorem Farm699.odd_c_identity_minus \
  --theorem Farm699.half_odd_multiple_prime_power_row \
  --theorem Farm699.odd_multiple_prime_power_row \
  --theorem Farm699.covered_r5 \
  --theorem Farm699.uniform_gap_law \
  --theorem Farm699.uniform_shift_gap_law \
  --theorem Farm699.covered_uniform \
  --theorem Farm699.i4_gap_law_zero \
  --theorem Farm699.i4_gap_law_one \
  --theorem Farm699.i4_gap_law_two \
  --theorem Farm699.i4_gap_law_three \
  --theorem Farm699.covered_i4 \
  --theorem Farm699.i4_half_prime_power_row \
  --theorem Farm699.even_multiple_prime_power_row \
  --theorem Farm699.i4_three_prime_power_row \
  --theorem Farm699.covered_r6 \
  --theorem Farm699.covered_i4_r6 \
  --theorem Farm699.lucas_witness_self \
  --theorem Farm699.large_divisor_successor_row \
  --theorem Farm699.large_odd_divisor_row \
  --theorem Farm699.large_odd_divisor_row_of_bound \
  --theorem Farm699.i5_half_prime_power_row \
  --theorem Farm699.i5_half_power_midpoint \
  --theorem Farm699.covered_r7 \
  --theorem Farm699.covered_i4_r7 \
  --theorem Farm699.covered_i5_r7 \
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
  --theorem Farm699.variant_reduction_thm \
  --theorem Farm699.shape_dvd_thm \
  --theorem Farm699.coprime_dvd_choose_thm \
  --theorem Farm699.large_divisor_family_thm \
  --theorem Farm699.strict_large_divisor_thm \
  --theorem Farm699.prime_power_family_thm \
  --theorem Farm699.lucas_witness_thm \
  --theorem Farm699.radical_family_thm \
  --theorem Farm699.squarefree_family_thm \
  --theorem Farm699.three_power_row_thm \
  --theorem Farm699.prime_power_row_thm \
  --theorem Farm699.odd_part_row_thm \
  --theorem Farm699.off_sixteen_thm \
  --theorem Farm699.covered_more_thm \
  --theorem Farm699.odd_part_gap_law_thm \
  --theorem Farm699.even_gap_law_thm \
  --theorem Farm699.half_gap_law_thm \
  --theorem Farm699.half_prime_power_row_thm \
  --theorem Farm699.three_prime_power_row_thm \
  --theorem Farm699.covered_r4_thm \
  --theorem Farm699.half_c_identity_thm \
  --theorem Farm699.odd_c_identity_plus_thm \
  --theorem Farm699.odd_c_identity_minus_thm \
  --theorem Farm699.half_odd_multiple_prime_power_row_thm \
  --theorem Farm699.odd_multiple_prime_power_row_thm \
  --theorem Farm699.covered_r5_thm \
  --theorem Farm699.uniform_gap_law_thm \
  --theorem Farm699.uniform_shift_gap_law_thm \
  --theorem Farm699.covered_uniform_thm \
  --theorem Farm699.i4_gap_law_zero_thm \
  --theorem Farm699.i4_gap_law_one_thm \
  --theorem Farm699.i4_gap_law_two_thm \
  --theorem Farm699.i4_gap_law_three_thm \
  --theorem Farm699.covered_i4_thm \
  --theorem Farm699.i4_half_prime_power_row_thm \
  --theorem Farm699.even_multiple_prime_power_row_thm \
  --theorem Farm699.i4_three_prime_power_row_thm \
  --theorem Farm699.covered_r6_thm \
  --theorem Farm699.covered_i4_r6_thm \
  --theorem Farm699.lucas_witness_self_thm \
  --theorem Farm699.large_divisor_successor_row_thm \
  --theorem Farm699.large_odd_divisor_row_thm \
  --theorem Farm699.large_odd_divisor_row_of_bound_thm \
  --theorem Farm699.i5_half_prime_power_row_thm \
  --theorem Farm699.i5_half_power_midpoint_thm \
  --theorem Farm699.covered_r7_thm \
  --theorem Farm699.covered_i4_r7_thm \
  --theorem Farm699.covered_i5_r7_thm

echo "RESULT: PASS"
