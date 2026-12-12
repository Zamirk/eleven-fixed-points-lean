#!/usr/bin/env bash
# Run with Lean 4.33.1 and the pinned Mathlib on the search path.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' Proofs/*.lean; then
  echo 'Unexpected proof bypass or extra axiom.' >&2
  exit 1
fi
for mod in Base Problem Reduction Baxter Five Nine Words Bands Gaps Extrema Central OuterBands Exclude68 Exclude1018 Mirror Shape Subdivision Additional TwoTargets ElevenFold TransientBounds Turning Transient Itinerary Potential Zones AllPeriods Components Eleven Twelve Orders Orbit02 Orbit09 Orbit11 Orbit12 Orbit17 Classification MainResult Reciprocal Joint Joint2 Joint9 Joint17 JointCases JointCount JointConsequences; do
  lean -j1 -M4800 -DElab.async=false --root=Proofs -o "$out/$mod.olean" "Proofs/$mod.lean"
done
lean -j1 -M4800 -DElab.async=false Audit.lean | tee "$out/audit.txt"
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 60
for name in $(sed -n 's!^#print axioms !!p' Audit.lean); do
  expected="depends on axioms: [propext, Classical.choice, Quot.sound]"
  if [[ "$name" == "ElevenCrossing.ZoneBounds.gain" ]]; then
    expected="depends on axioms: [propext]"
  elif [[ "$name" == "ElevenCrossing.guarantee_recurrence" ]]; then
    expected="depends on axioms: [propext, Quot.sound]"
  fi
  grep -Fxq "'$name' $expected" "$out/audit.txt" || {
    echo "Unexpected axioms for $name" >&2
    exit 1
  }
done
for mod in Base Problem Reduction Baxter Five Nine Words Bands Gaps Extrema Central OuterBands Exclude68 Exclude1018 Mirror Shape Subdivision Additional TwoTargets ElevenFold TransientBounds Turning Transient Itinerary Potential Zones AllPeriods Components Eleven Twelve Orders Orbit02 Orbit09 Orbit11 Orbit12 Orbit17 Classification MainResult Reciprocal Joint Joint2 Joint9 Joint17 JointCases JointCount JointConsequences; do
  LEAN_NUM_THREADS=1 leanchecker -v "$mod"
done
echo 'Kernel replay completed.'
