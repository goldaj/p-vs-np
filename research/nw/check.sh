#!/usr/bin/env bash
# No network, external Lean packages, or GitHub Actions required.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
lean_bin=$(command -v "${1:-lean}")
lean_bin=$(cd -- "$(dirname -- "$lean_bin")" && printf "%s/%s" "$PWD" "$(basename -- "$lean_bin")")
case "$("$lean_bin" --version)" in
  *"version 4.36.0"*) ;;
  *) printf 'Lean 4.36.0 required\n' >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$here/lean"
export LEAN_PATH="$tmp"
for unit in \
  BandColorCore HardWitnessCore MAPerturbation NWGridCore NWPrefix \
  NWHybridTelescoping NWPredictionBit NWRestrictedLookup WireRelocation \
  NWSeedSplit NWQuadraticParams NWConditioning NWOverlap NWSharedCircuit \
  NWHybridWords NWOrderedGrid NWCoefficientCatalogue NWBoundedResidue NWSyntheticRoot NWPrimeGrid NWBinaryLookup NWRecoverParameter NWExecutable NWAddressRoundtrip NWPivotWiring NWTwoArms NWConcretePivot NWNumericFooling NWGateBridge NWQuantifierOrder NWUnaryPrime NWUnaryStacks NWStackPrime WAMExactCountCore
do
  printf '\nChecking %s\n' "$unit"
  "$lean_bin" -o "$tmp/$unit.olean" "$unit.lean" > "$tmp/$unit.log" 2>&1 || {
    cat "$tmp/$unit.log"; exit 1;
  }
  cat "$tmp/$unit.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.' "$tmp/$unit.log"; then exit 1; fi
done
python3 "$here/tools/nw_grid_audit.py"
