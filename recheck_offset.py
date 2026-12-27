"""Rebuild and check all 128 closed angular strips of Theorem 19."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import argparse, os, subprocess, tempfile, sys
from time import monotonic
from oddsmall.replay import validate
root = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('-j', type=int, default=2)
p.add_argument('--save', required=True, type=Path)
p.add_argument('--ubsan', action='store_true')
args = p.parse_args()
args.save.mkdir(exist_ok=True,parents=True)
assert 1 <= args.j <= 128
start = monotonic()
def band(i):
    b,k = divmod(i,64)
    result = subprocess.check_output([exe,str(b),str(k),str(k+1)],text=True)
    if not result.startswith(f"beta={b} angle={k}/64  ") or "unresolved=0  " not in result or len(result.splitlines())!=1:
        raise ValueError(result)
    return i,result
with tempfile.TemporaryDirectory() as tmp:
    exe = Path(tmp)/'verify_offset'
    flags = ['-fsanitize=undefined', '-fno-sanitize-recover=all'] if args.ubsan else []
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-Wall','-Wextra',*flags,
                    root/'oddsmall/verify_offset.cpp','-o',exe],check=True)
    rows = [None]*128
    with ThreadPoolExecutor(max_workers=args.j) as workers:
        # Visit both orientations alternately. Each process handles exactly one strip.
        jobs = [workers.submit(band,k+64*b) for k in range(64) for b in [0,1]]
        for number,job in enumerate(as_completed(jobs),1):
            i,rows[i] = job.result()
            print(f"[{monotonic()-start:.1f}s] {number}/128 {rows[i]}",end='',flush=True)
    joined=''.join(rows)
    print(validate('offset',joined,''))
    (args.save/'offset.log').write_text(joined,encoding='utf8')
