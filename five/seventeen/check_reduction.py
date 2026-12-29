"""Recheck all stage 7 rows. Only six require either of the two finer scales."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from replay import F, ROOT, SCAN, check_row, require
from finish import finish


RATIOS = [(0,3,4,29), (0,2,6,31), (0,2,6,33), (1,3,5,30),
          (1,3,5,32), (1,2,6,32), (1,2,6,0)]


def ratio_match(j, d, g, points, t):
    if d != 7 or g > 4*F:
        return False
    def match(A, B, T, l, r):
        if not any(abs(l - u*F//2) <= F//128 and abs(r - u*F//2) <= F//128
                   for u in (T-34, T, T+34)):
            return False
        if any(128*max(abs(x-A*h), abs(y-B*h)) > h for x, y, h in points):
            return False
        if j == 0 and B == 6:
            return all(x <= 2*h and y <= 6*h for x,y,h in points)
        if j == 0 and B == 4:
            if not all(x >= 3*h and y >= 4*h for x,y,h in points):
                return False
            # The input domain is the relative interior of its hull.
            v = [7*x-y-17*h for x,y,h in points]
            return min(v) >= 0 and max(v) > 0 or max(v) <= 0 and min(v) < 0
        return j == 1
    return all(any(j == J and match(A,B,T,l,r) for J,A,B,T in RATIOS)
               for l,r in zip(t[::2], t[1::2]))


def check_ratios(options, tmp):
    exe = Path(tmp)/'ratio'
    sp.run([*options, ROOT/'ratio.cpp', '-o', exe], check=True)
    out = sp.check_output([exe], text=True)
    records = [list(map(int, row.split())) for row in out.splitlines()[1:]]
    require([tuple(r[:4]) for r in records] == RATIOS and
            all(len(r) == 11 and r[4] == 14 and r[-1] == 0 for r in records), records)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage7', type=Path)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--cxx', default='c++')
    parser.add_argument('--tail', type=Path)
    args = parser.parse_args()
    src = args.stage7.read_bytes()
    digest = sha256(src).hexdigest()
    require(digest == 'e5775ab3a1c99ca2ee3325bd1096d0b196e6034aff0e6005c110b7881b3ac8c8', digest)
    print('stage7', digest, flush=True)
    sp.run([sys.executable, '-B', ROOT/'constants.py'], check=True)
    sets = defaultdict(list)
    remaining = []
    bands = ratio_rows = ratio_bands = 0
    for line in src.decode('ascii').splitlines():
        j, d, idx, row = line.split(' ', 3)
        j, d, idx = int(j), int(d), int(idx)
        n = check_row(row)
        domain, angles = row.split(' T ')
        g, *v = map(int, domain.split()[2:])
        t = list(map(int, angles.split()))
        points = list(zip(v[::3], v[1::3], v[2::3]))
        if (j == 0 and d == 7 and g <= 6*F and 20*t[0] >= 7*F and 100*t[-1] <= 51*F
                and all(h < x and 20*x < 21*h and 17*h <= 2*y and 40*y < 341*h for x, y, h in points)):
            tag = 'wide'
        elif j > 0 and all(15*h <= 16*x <= 16*y <= 17*h for x, y, h in points):
            tag = 'cycle'
        elif j == 2 and d == 6:
            tag = 'strip'
        elif j in (5, 7, 9) or (j == 0 and all(2*x >= h and 4*x < 3*h
                                                 and 2*(y-x) == 17*h for x, y, h in points)):
            tag = 'axis'
        elif j == 0 and d == 7 and all(7*x == y and h <= x and 500*x < 503*h for x,y,h in points):
            tag = 'line'
        elif ratio_match(j, d, g, points, t):
            ratio_rows += 1
            ratio_bands += n
            continue
        else:
            remaining.append(line)
            bands += n
            continue
        sets[tag, j, d, idx].append(row)
    with TemporaryDirectory(prefix='p17-reduction-') as tmp:
        exe = Path(tmp)/'check'
        options = [args.cxx, '-std=c++17', '-O3', '-ffp-contract=off', '-D_GLIBCXX_ASSERTIONS',
                   '-fsanitize=undefined', '-fno-sanitize-recover=all']
        sp.run([*options, ROOT/'mirror.cpp', '-o', exe], check=True)
        def run(key):
            tag, j, d, idx = key
            rows = sets[key]
            r, edge, cap, steps, gap = ((5, 4, 200, 700, 10) if tag in ('strip', 'axis')
                                         else (4, 4, 150, 460, 8))
            cmd = [exe, *map(str, (j, d, 1024, r, edge, cap, steps, idx, 0, gap)), 'resume']
            p = sp.run(cmd, input=''.join(s+'\n' for s in rows), text=True, capture_output=True)
            m = SCAN.fullmatch(p.stdout.strip())
            require(p.returncode == 0 and not p.stderr and m, key, p.stderr, p.stdout[:250])
            nums = list(map(int, m.groups()))
            require(nums[:5] == [j, d, idx, 1, len(rows)] and nums[-1] == 0, key, nums)
            if tag in ('wide', 'line'):
                require(nums[5:10] == [len(rows), 0, 0, 0, 0], nums)
            return [len(rows), sum(map(check_row, rows)), *nums[5:]]
        totals = defaultdict(lambda: [0]*8)
        print('test j d idx rows bands domains trials nodes probes over open')
        keys = sorted(sets)
        with ThreadPoolExecutor(args.jobs) as pool:
            ratios = pool.submit(check_ratios, options, tmp)
            for key, metrics in zip(keys, pool.map(run, keys)):
                print(*key, *metrics)
                totals[key[0]] = [a+b for a,b in zip(totals[key[0]], metrics)]
            print(ratios.result(), end='')
    for tag in sorted(totals):
        print('total', tag, *totals[tag])
    print('ratio', ratio_rows, 'rows', ratio_bands, 'bands')
    print('before final tests', len(remaining), 'rows', bands, 'bands')
    require((totals['wide'][0], totals['cycle'][0], totals['strip'][0], totals['axis'][0],
             totals['line'][0], ratio_rows, len(remaining)) == (582,1799,88,405,108,228,62), totals)
    require(sum(x[1] for x in totals.values()) + ratio_bands + bands == 6092, 'bands')
    if args.tail:
        with args.tail.open('x') as f:
            for line in remaining:
                print(line, file=f)
    with TemporaryDirectory(prefix='p17-tail-') as tmp:
        exe = Path(tmp)/'check'
        sp.run([*options, ROOT/'mirror.cpp', '-o', exe], check=True)
        finish(remaining, options, tmp, exe, args.jobs)
    print('verified stage7 3272 rows 6092 bands open 0')


if __name__ == '__main__':
    main()
