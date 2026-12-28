"""Finite checks for the proof on the regular 13-gon.

Use a fresh output directory. Keep Python assertions enabled. Parts other
than python only require a C++17 compiler and Python standard library.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import product
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PY_TESTS = ['five/certificate', 'oddsmall/reflection_certificate', 'oddsmall/reflection_small',
            'oddsmall/verify_span', 'oddsmall/verify_gap', 'oddsmall/verify_direct11',
            'oddsmall/verify_direct13', 'seven/characters', 'oddsmall/check_identities']


def require(test, *details):
    if not test:
        raise RuntimeError(*details)


def parallel(tasks, fn, jobs):
    with ThreadPoolExecutor(jobs) as pool:
        pending = [pool.submit(fn, task) for task in tasks]
        for i, fut in enumerate(as_completed(pending), 1):
            fut.result()
            if i % 10 == 0 or i == len(tasks):
                print('completed', i, '/', len(tasks), flush=True)


def run(cmd, cwd, dest, text=None):
    with dest.open('x') as stdout, dest.with_suffix('.err').open('x') as stderr:
        p = sp.run(list(map(str, cmd)), cwd=cwd, input=text, text=True, stdout=stdout, stderr=stderr)
    require(p.returncode == 0, cmd, dest, p.returncode)
    # The two older checkers write their periodic progress to stderr.
    progress = {
        'h3': r'\d+ depth \d+ w\d+ made \d+ thin \d+ at (?:-?\d+\.\d+ ){4}s \d+\.\d+',
        'offset': r'leaves \d+ made \d+ unresolved 0 w \d+ at (?:-?\d+\.\d+ ){5}cpu \d+\.\d+',
    }
    for msg in dest.with_suffix('.err').read_text().splitlines():
        k = Path(cmd[0]).name
        require(k in progress and re.fullmatch(progress[k], msg), cmd, msg)


def algebra(out, args):
    out.mkdir()

    def one(name):
        f = ROOT/(name+'.py')
        run([sys.executable, '-B', f], f.parent, out/(f.stem+'.txt'))
        print('checked', name, flush=True)

    parallel(PY_TESTS, one, min(3, args.jobs))
    for name in ('certificate', 'reflection_certificate'):
        rows = (out/(name+'.txt')).read_text().splitlines()
        require(len(rows) == 8 and all(r.startswith(f'{j} ') and r.endswith(' []')
                                       for j, r in enumerate(rows)), name)
    rows = (out/'reflection_small.txt').read_text().splitlines()
    require([r.split()[:3] for r in rows] == [['small', str(i), str(p)]
            for i in (0, 1) for p in (11, 13)], 'reflection_small')
    rows = (out/'verify_direct13.txt').read_text().splitlines()
    rows = [s for s in rows if s.startswith('row ')]
    require(len(rows) == 5 and all(r.startswith(f'row {i} ') and r.endswith(' surviving 0')
                                    for i, r in enumerate(rows, 1)), 'direct13')
    require((out/'check_identities.txt').read_text().strip() == 'identities verified', 'identities')
    chars = (out/'characters.txt').read_text().splitlines()
    require([s for s in chars if re.match(r'^\d+ 0 ', s)] == [
        '3 0 [(1, 2), (2, 1)]',
        '6 0 [(2, 3), (3, 2), (3, 4), (4, 3)]',
        '6 0 [(2, 1), (2, 5), (3, 2), (3, 4), (4, 1), (4, 5)]',
        '6 0 [(1, 2), (1, 5), (2, 1), (4, 5), (5, 1), (5, 4)]',
    ], 'character types')
    (out/'summary.txt').write_text(''.join(name+' ok\n' for name in PY_TESTS))


def fixed(out, args):
    raw = out/'raw'
    raw.mkdir(parents=True)
    sources = {'rot': 'orbits.cpp', 'h3': 'h3/verify.cpp', 'offset': 'offset/cover.cpp'}
    opts = ['-std=c++17', '-O3', '-Wall', '-Wextra', '-ffp-contract=off', '-D_GLIBCXX_ASSERTIONS']
    if not args.fast:
        opts += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    tasks = [('rot',)]
    tasks += [('h3', 13, 16, j, j+1) for j in range(16)]
    tasks += [('offset', 13, b, 64, j, j+1) for b, j in product([0, 1], range(64))]
    require(len(tasks) == len(set(tasks)) == 145, 'job count')

    def filename(t):
        return raw / ('_'.join(map(str, t))+'.txt')

    with TemporaryDirectory(prefix='p13-fixed-') as tmp:
        build = Path(tmp)
        parallel(list(sources), lambda k: sp.run([args.cxx, *opts, HERE/sources[k], '-o', build/k],
                                                 check=True), min(args.jobs, 3))

        def one(t):
            inp = (HERE/'cover.tsv').read_text() if t[0] == 'rot' else None
            run([build/t[0], *t[1:]], HERE, filename(t), inp)

        parallel(tasks, one, args.jobs)

    rot = filename(('rot',)).read_text().strip()
    require(re.fullmatch(r'covered 212 patterns 18576 intervals \d+ nodes', rot), rot)
    summary = [rot]
    for tag, b in [('h3', None), ('offset', 0), ('offset', 1)]:
        name = tag if b is None else tag+str(b)
        n = 16 if b is None else 64
        total, records = 0, []
        for j in range(n):
            t = (tag, 13, n, j, j+1) if b is None else (tag, 13, b, n, j, j+1)
            txt = filename(t).read_text()
            rows = txt.splitlines()
            require(len(rows) == 2, t, rows[:2])
            pattern = (rf'n=13 v={j}/16 boxes (\d+) +certificates \d+ +cpu [0-9.]+' if b is None else
                       rf'n=13 beta={b} a={j}/64 leaves=(\d+) made=\d+ unresolved=0 cpu [0-9.]+')
            m = re.fullmatch(pattern, rows[0].strip())
            require(m and int(m[1]) > 0, t, rows[0])
            total += int(m[1])
            records.append(txt)
        (out/(name+'.txt')).write_text(''.join(records))
        summary.append(f'{name} bands {n} leaves {total} open 0')
    print(*summary, sep='\n', flush=True)
    (out/'summary.txt').write_text('\n'.join(summary)+'\n')


def main():
    require(__debug__, 'Python assertions must be enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--cxx', default=os.environ.get('CXX', 'c++'))
    p.add_argument('--part', choices=('all', 'python', 'fixed', 'ap', 'mixed'), default='all')
    p.add_argument('--fast', action='store_true', help='omit UBSan')
    args = p.parse_args()
    require(args.jobs > 0, 'jobs')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    start = monotonic()
    for name in ('python', 'fixed', 'ap', 'mixed'):
        if args.part not in ('all', name):
            continue
        if name == 'python':
            algebra(out/name, args)
        elif name == 'fixed':
            fixed(out/name, args)
        else:
            cmd = [sys.executable, '-B', HERE/'thirteen'/('replay_'+name+'.py'), '--out', out/name,
                   '--jobs', str(args.jobs), '--cxx', args.cxx]
            if args.fast:
                cmd.append('--fast')
            sp.run(cmd, check=True)
        print('passed', name, round(monotonic()-start, 2), 's', flush=True)


if __name__ == '__main__':
    main()
