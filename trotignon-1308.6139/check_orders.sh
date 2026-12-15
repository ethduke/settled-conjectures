#!/usr/bin/env bash
# Run with Lean and the pinned Mathlib on the search path, e.g. lake env bash check_orders.sh
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
trap 'rm -f "$out"/*.olean; rmdir "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for f in OrdersCheck OrdersSound OrdersScan OrdersInduction OrdersFlip \
         OrdersCert0 OrdersCert1 OrdersCert2 OrdersObstructions \
         TrotignonSelfComplementary TrotignonMinimality Wang624 WangMinimum AllOrders; do
  echo "Checking $f"
  lean -j2 -DwarningAsError=true -Dexponentiation.threshold=1024 -R "$src" \
    -o "$out/$f.olean" "$src/$f.lean"
done
