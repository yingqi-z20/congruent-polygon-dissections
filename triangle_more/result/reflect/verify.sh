#!/bin/sh
# Execute this in the directory containing these sources.
set -eu
PYTHON=${PYTHON:-python3}
CXX=${CXX:-c++}
work=$(mktemp -d "${TMPDIR:-/tmp}/triangle-reflect-XXXXXX")
printf 'Temporary build folder: %s\n' "$work"
for src in penta final eight
do
    "$CXX" -std=c++17 -O3 "$src.cpp" -o "$work/$src"
done
"$PYTHON" -B quotient.py
"$PYTHON" -B bounds.py --exe "$work/penta" --write "$work/table.txt"
cmp table.txt "$work/table.txt"
"$PYTHON" -B final.py "$work/final"
"$PYTHON" -B eight.py > "$work/eight.in"
"$work/eight" < "$work/eight.in"
printf 'OK\n'
