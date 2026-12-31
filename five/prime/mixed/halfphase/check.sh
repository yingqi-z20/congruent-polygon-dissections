#!/bin/sh
# Run at the repository root, passing a new or existing output directory.
set -eu
src=five/prime/mixed/halfphase
out=$1
CXX=${CXX:-c++}
JOBS=${JOBS:-2}
mkdir -p "$out"
for f in stack cover orb fs
do
    "$CXX" -std=c++17 -O3 -DAUDIT -fsanitize=undefined -fno-sanitize-recover=all "$src/$f.cpp" -o "$out/$f"
done
"$out/stack" 15 wedge >"$out/wedge"
test ! -s "$out/wedge"
"$out/stack" 9 >"$out/regions"
for d in 256 512 1024
do
    "$out/cover" "$d" <"$out/regions" >"$out/v$d"
done
python3 -B "$src/band.py" "$out/orb" "$JOBS" "$out/v256" "$out/v512" "$out/v1024"
