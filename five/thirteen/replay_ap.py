"""Rebuild the 1,120 arithmetic-progression angle bands for the 13-gon."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from math import gcd
from pathlib import Path
import argparse
import os
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from time import monotonic


def bands():
    return [(13, h, s, b, k) for h in range(9, 39, 3)
            for b in range(1 + (h % 6 == 0))
            for s in range(1, (h+1)//2) if gcd(h, s) == 1 for k in range(16)]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--cxx', default=os.environ.get('CXX', 'c++'))
    p.add_argument('--fast', action='store_true', help='omit UBSan')
    a = p.parse_args()
    out = a.out.resolve()
    src = Path(__file__).resolve().parents[2] / 'oddsmall'
    tasks = bands()
    if len(tasks) != 1120 or len(set(tasks)) != 1120 or a.jobs < 1:
        raise ValueError('band list or thread count')
    raw = out/'raw'
    raw.mkdir(parents=True, exist_ok=False)
    start = monotonic()
    options = ['-O3', '-std=c++17', '-ffp-contract=off', '-Wall', '-Wextra',
               '-D_GLIBCXX_ASSERTIONS']
    if not a.fast:
        options += ['-fsanitize=undefined', '-fno-sanitize-recover=all']

    def path(args):
        return raw / ('-'.join(map(str, args)) + '.txt')

    def one(args):
        dest = path(args)
        with dest.open('x') as f, dest.with_suffix('.err').open('x') as g:
            special = {(13, 9, 1, 0, 3): 0, (13, 12, 1, 1, 14): 1}
            cmd = [aux, str(special[args])] if args in special else [exe, *map(str, args)]
            r = sp.run(cmd, stdout=f, stderr=g)
        if r.returncode or dest.with_suffix('.err').stat().st_size or len(dest.read_text().splitlines()) != 1:
            return args

    failed = []
    with TemporaryDirectory(prefix='p13-ap-') as work:
        exe = Path(work)/'ap'
        sp.run([a.cxx, *options, src/'verify_prime_ap.cpp', '-o', exe], check=True)
        aux = Path(work)/'ap13'
        sp.run([a.cxx, *options, Path(__file__).resolve().with_name('ap13.cpp'), '-o', aux], check=True)
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            results = [pool.submit(one, t) for t in tasks]
            for i, r in enumerate(as_completed(results), 1):
                err = r.result()
                if err:
                    print('failed', *err, flush=True)
                    failed.append(err)
                if i % 80 == 0:
                    print(i, '/', len(tasks), round(monotonic()-start, 2), 's', flush=True)
    if failed:
        raise RuntimeError(failed)
    log = out/'ap.txt'
    log.write_text(''.join(path(t).read_text() for t in tasks))
    txt = sp.check_output([sys.executable, '-B', src/'prime_ap_log.py', log, '13'], text=True)
    print(txt, end='')
    (out/'ap_count.txt').write_text(txt)


if __name__ == '__main__':
    main()
