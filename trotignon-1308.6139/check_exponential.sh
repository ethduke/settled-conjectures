#!/usr/bin/env bash
# Usage from a Lake project with the pinned Mathlib: lake env bash /path/to/check_exponential.sh
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
trap 'rm -f "$out"/*.olean; rmdir "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for f in GapCheck TrotignonSelfComplementary TrotignonMinimality Wang624 WangMinimum WangDistinct \
         GapBase GapRigidity GapBuild GapCuts GapCount ExpFinite ExpModules ExpTransfer ExpFamily ExpCount ExpGrowth; do
  echo "Checking $f"
  lean -j1 -DwarningAsError=true -Dexponentiation.threshold=1024 -R "$src" \
    -o "$out/$f.olean" "$src/$f.lean"
done
