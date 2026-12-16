#!/bin/sh
set -eu
cd "$(dirname "$0")"
S=../..
for x in block_enum predicates; do
  c++ -std=c++17 -O3 -Wall -Wextra "$x.cpp" -o "$x"
done
./block_enum "$S/wang16.csv" > blocks.log
./predicates "$S/wang16.csv" > predicates.log
python3 -B sensitivity.py > sensitivity.log
python3 -B cross.py "$S" > cross.log
python3 -B roles.py > roles.log
cat blocks.log predicates.log sensitivity.log cross.log roles.log
