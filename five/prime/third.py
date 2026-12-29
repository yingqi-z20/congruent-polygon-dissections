"""Independent order-three bands with the common rigorous box checker."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import re
from subprocess import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sides', type=int)
    parser.add_argument('--parts', type=int, default=16)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--cxx', default=os.environ.get('CXX', 'c++'))
    parser.add_argument('--fast', action='store_true')
    parser.add_argument('--lattice', action='store_true')
    parser.add_argument('--edge', action='store_true', help='clip sides, also use the lattice')
    parser.add_argument('--tight', action='store_true', help='use path-dependent error allowance')
    parser.add_argument('--crop', action='store_true', help='recenter grid candidates via clipping, also use the lattice')
    parser.add_argument('--first', type=int, default=0)
    parser.add_argument('--stop', type=int, help='exclusive band limit')
    a = parser.parse_args()
    if a.stop is None:
        a.stop = a.parts
    if not 0 <= a.first < a.stop <= a.parts:
        raise ValueError(a.first, a.stop, a.parts)
    indices = range(a.first, a.stop)
    if not 5 <= a.sides <= 50 or not 2 <= a.parts <= 2**20 or a.parts & (a.parts-1):
        raise ValueError(a)
    src = Path(__file__).resolve().with_name('lattice.cpp' if a.lattice or a.edge or a.crop else 'third.cpp')
    a.out.mkdir(parents=True, exist_ok=False)
    exe = (a.out/'checker').resolve()
    flags = [] if a.fast else ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    if a.edge:
        flags.append('-DTEST_EDGE')
    if a.tight:
        flags.append('-DPRIME_TIGHT')
    if a.crop:
        flags.append('-DTEST_CROP')
    run([a.cxx, '-std=c++17', '-O3', '-ffp-contract=off', '-D_GLIBCXX_ASSERTIONS',
         *flags, src, '-o', exe], check=True)

    def part(index):
        out, err = [a.out/f'{index}.{s}' for s in ['txt','err']]
        with out.open('x') as f, err.open('x') as g:
            p = run([exe, str(a.sides), str(a.parts), str(index)], stdout=f, stderr=g)
        if p.returncode:
            print('failed', index, p.returncode, err.read_text()[-280:], flush=True)
            return None
        rows = out.read_text().splitlines()
        m = re.fullmatch(rf'n={a.sides} v={index}/{a.parts} boxes (\d+)\s+certificates (\d+)\s+cpu [0-9.]+', rows[0])
        if not m or len(rows)!=2 or not re.fullmatch(r'(\s*\d+:\d+/\d+)+\s*',rows[1]):
            raise ValueError(index, rows)
        if any(not re.fullmatch(r'\d+ depth \d+ w\d+ made \d+ thin \d+ at (-?[0-9.]+ ){4}s [0-9.]+', row)
               for row in err.read_text().splitlines()):
            raise ValueError(index, err.read_text()[-200:])
        boxes, cert = map(int,m.groups())
        if boxes <= 0 or cert != sum(map(int,re.findall(r':(\d+)/',rows[1]))):
            raise ValueError(index, boxes, cert)
        print('passed', index, boxes, cert, flush=True)
        return boxes, cert, out.read_text()

    with ThreadPoolExecutor(a.jobs) as pool:
        tasks = {pool.submit(part,j): j for j in indices}
        results = {tasks[fut]: fut.result() for fut in as_completed(tasks)}
    missing = [j for j,r in sorted(results.items()) if r is None]
    if missing:
        raise RuntimeError('unverified bands',missing)
    (a.out/'h3.txt').write_text(''.join(results[i][2] for i in indices))
    if len(indices) != a.parts:
        print('partial range', a.first, a.stop, 'of', a.parts)
    print('order-three bands', len(indices), 'boxes', sum(r[0] for r in results.values()),
          'certificates', sum(r[1] for r in results.values()), flush=True)


if __name__ == '__main__':
    main()
