#!/usr/bin/env bash
# Use a scratch copy so generated binaries and logs stay out of the repository.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
work="$(mktemp -d)"
echo "Replay directory $work"
cp -R "$root" "$work/graphs"
cd "$work/graphs/review"
python3 -B reviewer_definition/check_definition.py
c++ -O3 -std=c++17 -Wall -Wextra cuts.cpp -o cuts
python3 -B audit.py
cmp cuts.csv "$root/review/cuts.csv"
bash reviewer_class/run.sh
cmp reviewer_class/profiles.csv "$root/review/reviewer_class/profiles.csv"
for f in review replay adversarial; do
  python3 -B "reviewer_growth/$f.py"
done
