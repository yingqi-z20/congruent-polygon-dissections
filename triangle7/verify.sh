#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${CXX:=c++}" "${PYTHON:=python3}"
export PYTHONDONTWRITEBYTECODE=1
"$PYTHON" -c 'import sys; assert sys.version_info >= (3, 10); sys.exit(not __debug__)'
work="$(mktemp -d "${TMPDIR:-/tmp}/triangle7.XXXXXXXX")"
echo "Verification directory $work"
for stage in cyclic singular pole power dihedral d3 quarter; do
    echo "Checking $stage"
    if [ -e "${stage}_filter.cpp" ]; then
        "$CXX" -std=c++17 -O3 "${stage}_filter.cpp" -o "$work/$stage"
        "$work/$stage" >"$work/$stage.txt"
        "$PYTHON" "${stage}_certificate.py" <"$work/$stage.txt" >"$work/$stage.log"
    else
        "$CXX" -std=c++17 -O3 "${stage}_certificate.cpp" -o "$work/$stage"
        "$work/$stage" >"$work/$stage.log"
    fi
    tail -n 3 "$work/$stage.log"
done
for stage in finite low; do
    echo "Checking $stage"
    "$CXX" -std=c++17 -O3 "${stage}_certificate.cpp" -o "$work/$stage"
    "$PYTHON" "${stage}_certificate.py" >"$work/$stage.txt"
    "$work/$stage" <"$work/$stage.txt" >"$work/$stage.log"
    tail -n 5 "$work/$stage.log"
done
echo "All checks in verify.sh passed."
