#!/usr/bin/env bash
# In a Lake environment with the pinned Mathlib: lake env bash /path/to/check_all.sh
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d)"
echo "Clean build directory $out"
mkdir "$out/src"
cp "$root"/review/{build.py,SOURCES.sha256} "$out/"
cp "$root"/*.lean "$out/src/"
python3 "$out/build.py"
