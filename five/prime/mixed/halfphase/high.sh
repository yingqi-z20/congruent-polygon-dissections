#!/bin/sh
# Call from the repository root. No external solver or certificate search.
set -eu
src=five/prime/mixed/halfphase
out=$1
CXX=${CXX:-c++}
mkdir -p "$out"
for f in stack cover gamma
do
    "$CXX" -std=c++17 -O3 -DAUDIT -fsanitize=undefined -fno-sanitize-recover=all "$src/$f.cpp" -o "$out/$f"
done
"$out/stack" 21 high >"$out/high"
for d in 128 256 512 1024 2048
do
    "$out/cover" "$d" <"$out/high" >"$out/upper$d"
done
python3 -B "$src/high.py" "$out/gamma" "$out" 复核记录/素数边/半圈相位/大角权重.txt
