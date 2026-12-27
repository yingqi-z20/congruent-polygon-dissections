#!/bin/sh
# 在本目录执行。参数为一处新的、用于存放中间文件的目录。
set -eu
test "$#" = 1
out=$1
mkdir "$out"
python=${PYTHON:-python3}
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
"$python" -B -c 'import sys; assert sys.version_info >= (3,10); sys.exit(0 if __debug__ else 1)'
"$python" -B orders.py
"$python" -B profiles.py 47 "$out/a.json" >"$out/profiles.log"
"$python" -B combine.py "$out/a.json" "$out/b.json" 95 3000000 >"$out/combine.log"
"$python" -B large.py "$out/b.json" "$out/c.json" >"$out/large.log"
"$python" -B small.py "$out/b.json" "$out/c.json" "$out/d.json" >"$out/small.log"
"$python" -B roots.py "$out/b.json" "$out/d.json" "$out/e.json" >"$out/roots.log"
"$python" -B final.py "$out/e.json"
