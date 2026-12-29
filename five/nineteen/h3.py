"""Recheck all 16 order-three bands from a clean directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
from subprocess import run

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--cxx', default=os.environ.get('CXX', 'c++'))
    a = parser.parse_args()
    src = Path(__file__).resolve().parent.parent/'h3'/'verify.cpp'
    a.out.mkdir(parents=True, exist_ok=False)
    exe = (a.out/'checker').resolve()
    run([a.cxx, '-std=c++17', '-O3', '-ffp-contract=off', '-D_GLIBCXX_ASSERTIONS',
         '-fsanitize=undefined', '-fno-sanitize-recover=all', src, '-o', exe], check=True)

    def part(index):
        p = run([exe, '19', '16', str(index), str(index+1)], capture_output=True,
                text=True, check=True)
        (a.out/f'{index}.txt').write_text(p.stdout)
        (a.out/f'{index}.err').write_text(p.stderr)
        rows = p.stdout.splitlines()
        m = re.fullmatch(rf'n=19 v={index}/16 boxes (\d+)\s+certificates (\d+)\s+cpu [0-9.]+', rows[0])
        if not m or len(rows)!=2 or not re.fullmatch(r'(\s*\d+:\d+/\d+)+\s*',rows[1]):
            raise ValueError(index, p.stdout, p.stderr[-200:])
        if any(not re.fullmatch(r'\d+ depth \d+ w\d+ made \d+ thin \d+ at (-?[0-9.]+ ){4}s [0-9.]+', row)
               for row in p.stderr.splitlines()):
            raise ValueError(index, p.stderr[-200:])
        boxes, cert = map(int,m.groups())
        if boxes <= 0 or cert != sum(map(int,re.findall(r':(\d+)/',rows[1]))):
            raise ValueError(index, boxes, cert)
        print('passed', index, boxes, cert, flush=True)
        return boxes, cert, p.stdout

    with ThreadPoolExecutor(a.jobs) as pool:
        results = list(pool.map(part, range(16)))
    (a.out/'h3.txt').write_text(''.join(r[2] for r in results))
    print('order-three bands 16 boxes', sum(r[0] for r in results),
          'certificates', sum(r[1] for r in results), flush=True)

if __name__ == '__main__':
    main()
