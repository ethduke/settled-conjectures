#!/bin/bash
# Run on Linux with Lean 4.33.1 and Mathlib dependencies in LEAN_PATH.
# Supply the pinned public source folder, EXPORTER and CHECKER_BIN.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "${1:?Path to trotignon-1308.6139}" && pwd)
: "${EXPORTER:?Absolute path to lean4export}" "${CHECKER_BIN:?Lean 4.37.0 bin directory}" "${LEAN_PATH:?Absolute Mathlib search path}"
out=$(mktemp -d)
echo "New working directory $out"
cd "$out"
mkdir src
cp "$src"/*.lean src/
cp "$here"/{build.py,SOURCES.sha256,roots.txt} .
sha256sum -c SOURCES.sha256
sed -i "s/ThreadPoolExecutor(6)/ThreadPoolExecutor(1)/;s/len(jobs)>=6/len(jobs)>=1/" build.py
python3 -u build.py >build.log
grep 'Built 65 of 65' build.log
grep 'Axiom reports 62 standard axioms only' build.log
export LEAN_SYSROOT=$(lean --print-prefix)
export LEAN_PATH="$PWD/fresh:$LEAN_PATH"
"$EXPORTER" Audit -- $(cat roots.txt) >proof.ndjson 2>export.err
test ! -s export.err
python3 -IS "$here/inspect-export.py" proof.ndjson $(cat roots.txt)
sha256sum -c "$here/proof.sha256"
cmp proof.json "$here/proof.json"
export PATH="$CHECKER_BIN:$PATH"
unset LEAN_PATH LEAN_SYSROOT
bash "$here/check.sh" nano
bash "$here/check.sh" leche
grep -E '^con-leche: accepted [0-9]+ declarations \(--verified\)$' leche.log
