#!/bin/sh
# Run after make. Use a fresh working prefix to preserve earlier results.
set -eu
BIN=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
P=${1:?Please supply a fresh prefix}
PY=${PYTHON:-python3}
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"$PY" "$BIN/prepare20.py" "$P"
"$BIN/build20" "$P"
FAST=2 "$BIN/mergezero" "$P.raw" "$P"
"$BIN/projected" "$P" "$P.cand" 600 .004 .20 100
WEIGHT=.11 "$BIN/lscorrect" "$P" "$P.cand" "$P.ls" 1300 .005 100
WEIGHT=.6 "$BIN/lscorrect" "$P" "$P.ls" "$P.ls2" 5500 .003 200
"$BIN/build20" "$P" "$P.ls2"
"$BIN/checkpoint" "$P.fg" 200 "$P.front"
"$BIN/extend" "$P.front" "$P.middle" 3 110 3 0 400 100 3 0 600 95 3 0 1500
"$BIN/complete" "$P.middle" "$P.done" "$P.tail" -2 -1 3000 10000 100000
if test ! -f "$P.done"; then
    "$PY" "$BIN/exacttail.py" "$P.tail"
    SOL=1 "$BIN/complete" "$P.middle" "$P.done" "$P.tail" -2 -1 3000 10000 100000
fi
"$PY" "$BIN/audit.py" "$P.fg" "$P.done"
"$BIN/unpack" "$P" "$P.done" "$P.weights"
"$PY" "$BIN/export20.py" "$P" "$P.weights"
