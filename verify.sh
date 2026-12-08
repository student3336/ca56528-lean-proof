#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.19.0,"* ]]
if grep -En '\b(sorry|admit|native_decide|axiom)\b' -- *.lean; then
  echo "Unexpected proof escape or declaration" >&2
  exit 1
fi
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
export LEAN_PATH="$temp"
{
  for module in Gaps Particles Transient Sharp Rings Density Orbit; do
    lean -DwarningAsError=true -o "$temp/$module.olean" "$module.lean"
  done
} | tee "$temp/audit"
for name in motion_bits sharp_all_rings density_upper_raw density_sharp_raw raw_orbit_formula barrier_growth_formula onCycle_iff_window raw_onCycle_iff; do
  grep -Fx "'CA56528.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temp/audit" >/dev/null
done
echo "All eight headline declarations passed the axiom audit."
