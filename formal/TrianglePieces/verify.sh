#!/usr/bin/env bash
# Rebuild only the triangle-count modules, then audit and replay them.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || (${1:-} != "" && ${1:-} != --fresh) ]]; then
  echo "usage: bash TrianglePieces/verify.sh [--fresh]" >&2
  exit 2
fi
out=.lake/build/lib/lean
deps=()
for name in AreaTriangle Center HalfOddTriangle WindingConvex RotationProbe TriGridBisect \
            WindingTile WindingTileFrame CommonCenter Euclidean; do
  if [[ ! -f "$out/Poly/$name.olean" ]]; then
    deps+=("+Poly.$name:olean")
  fi
done
if (( ${#deps[@]} )); then
  lake build "${deps[@]}"
fi
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
mkdir -p "$out/TrianglePieces"
lean --version
build_module() {
  echo "Checking $1.lean"
  lean -j"$LEAN_NUM_THREADS" -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
for name in Angles Balance Frame Diagram Centers Zero Lens Two Sides One \
            VertexFan Bisect Construction Statement; do
  build_module "TrianglePieces/$name"
done
build_module TrianglePieces
lean -j"$LEAN_NUM_THREADS" -DwarningAsError=true TrianglePieces/Check.lean
if [[ ${1:-} == --fresh ]]; then
  leanchecker --fresh --verbose TrianglePieces
else
  leanchecker --verbose TrianglePieces
fi
