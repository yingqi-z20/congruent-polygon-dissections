#!/bin/sh
# From the repository root. No solver or LP library required.
set -eu
src=five/prime/mixed/halfphase
cert=复核记录/素数边/半圈相位
out=$1
CXX=${CXX:-c++}
JOBS=${JOBS:-2}
mkdir -p "$out"
for f in stack cover fs progress orb gamma
do
    "$CXX" -std=c++17 -O3 -DAUDIT -fsanitize=undefined -fno-sanitize-recover=all "$src/$f.cpp" -o "$out/$f"
done
"$out/stack" 12 low >"$out/low12"
python3 -B "$src/low.py" "$out" "$JOBS" "$cert/小角权重.txt" "$cert/小角高阶.txt"
