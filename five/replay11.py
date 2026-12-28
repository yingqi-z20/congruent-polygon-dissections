"""Recompute the finite checks used by the regular undecagon proof.

Each invocation uses a new output directory.  The C++ runs include UBSan
by default. --part positive delegates to the positive-center verifier.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import product
from math import gcd
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from time import monotonic

here = Path(__file__).resolve().parent
root = here.parent
odd = root / 'oddsmall'


def check(ok, msg):
    if not ok:
        raise RuntimeError(str(msg))


def build(source, dest, args):
    opts = ['-std=c++17', '-O3', '-Wall', '-Wextra', '-ffp-contract=off',
            '-D_GLIBCXX_ASSERTIONS']
    if not args.fast:
        checks = 'address,undefined' if args.asan else 'undefined'
        opts += ['-fsanitize='+checks, '-fno-sanitize-recover=all']
        if args.asan:
            opts += ['-fno-omit-frame-pointer']
    sp.run([args.cxx, *opts, str(source), '-o', str(dest)], check=True)


def parallel(tasks, worker, jobs):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {pool.submit(worker, item): item for item in tasks}
        for i, future in enumerate(as_completed(pending), 1):
            future.result()
            if i % 20 == 0 or i == len(tasks):
                print('completed', i, 'of', len(tasks), flush=True)


def run(cmd, cwd, out, inp=None):
    with out.open('x') as stdout, out.with_suffix('.err').open('x') as stderr:
        rc = sp.run(list(map(str, cmd)), cwd=cwd, stdout=stdout, stderr=stderr,
                    input=inp, text=True).returncode
    check(rc == 0, (cmd, rc, out))


def cpp(args, out):
    targets = {'rot': here/'orbits.cpp', 'h3': here/'h3/verify.cpp',
               'offset': here/'offset/cover.cpp', 'ap': odd/'verify_prime_ap.cpp',
               'chord': odd/'verify_chord11.cpp', 'negative': odd/'negative11/verify.cpp'}
    raw = out / 'raw'
    raw.mkdir()
    with TemporaryDirectory(prefix='n11-compiled-') as work:
        binpath = Path(work)
        parallel(list(targets),
                 lambda k: build(targets[k], binpath/k, args), min(args.jobs, 4))
        tasks = [('rot',), ('negative',)]
        tasks.extend(('chord', m, f) for m in range(1, 5)
                     for f in ([0] if m == 1 else [0, 1, -1]))
        tasks.extend(('h3', 11, 16, j, j+1) for j in range(16))
        tasks.extend(('offset', 11, b, 64, j, j+1) for b, j in product([0, 1], range(64)))
        tasks.extend(('ap', 11, h, a, b, j, j+1)
                     for h in range(9, 33, 3) for b in range(1 + int(h % 6 == 0))
                     for a in range(1, (h+1)//2) if gcd(a,h)==1 for j in range(16))
        check(len(tasks)==len(set(tasks))==924, 'job count')

        def filename(t):
            return raw / ('_'.join(map(str,t))+'.txt')

        def one(t):
            inp = (here/'cover.tsv').read_text() if t[0]=='rot' else None
            run([binpath/t[0], *t[1:]], here, filename(t), inp)

        parallel(tasks, one, args.jobs)
    texts = {}
    for tag in targets:
        texts[tag] = ''.join(filename(t).read_text() for t in tasks if t[0]==tag)
        (out/(tag+'.txt')).write_text(texts[tag])
    check(re.fullmatch(r'covered 212 patterns 18576 intervals \d+ nodes\n',
                       texts['rot']), 'rot')
    neg = texts['negative'].splitlines()
    check(neg[0].startswith('shift_systems=24 ') and len(neg)==14 and
          neg[-1]=='all twelve modes certified', 'negative')
    modes = set(product([3,-3,4],[0,1],[0,1]))
    for line in neg[1:-1]:
        match = re.fullmatch(r'mode=(-?\d+) half=(\d+) side=(\d+) .* unresolved=0', line)
        check(match, line)
        modes.remove(tuple(map(int,match.groups())))
    check(not modes, modes)
    ch = texts['chord'].splitlines()
    check(len(ch)==10, 'chord')
    for row, task in zip(ch, [t for t in tasks if t[0]=='chord']):
        check(row.startswith('m=%d mode=%d nodes=' % task[1:]), row)
    summary = [texts['rot'].strip(), 'negative shift 24 modes 12 unresolved 0', 'chord 10']
    for tag, n in [('h3',16), ('offset',128)]:
        lines = texts[tag].splitlines()
        check(len(lines)==2*n, tag)
        total = 0
        for k, header in enumerate(lines[::2]):
            if tag=='h3':
                pat = rf'n=11 v={k}/16 boxes (\d+) +certificates \d+ +cpu [0-9.]+'
            else:
                pat = (rf'n=11 beta={k//64} a={k%64}/64 leaves=(\d+) made=\d+ '
                       r'unresolved=0 cpu [0-9.]+')
            match = re.fullmatch(pat,header.strip())
            check(match and int(match[1])>0, header)
            total += int(match[1])
        summary.append(f'{tag} bands {n} leaves {total}')
    run([sys.executable,'-B',odd/'prime_ap_log.py',out/'ap.txt'], odd,out/'ap_count.txt')
    ap = (out/'ap_count.txt').read_text().splitlines()[-1]
    check(ap.startswith('all 768 '), ap)
    summary.append('ap '+ap)
    (out/'cpp.txt').write_text('\n'.join(summary)+'\n')
    print(*summary, sep='\n', flush=True)


def python(args, out):
    files = ['five/certificate', 'oddsmall/reflection_certificate',
             'oddsmall/reflection_small', 'oddsmall/verify_span', 'oddsmall/verify_gap',
             'oddsmall/verify_direct11', 'oddsmall/verify_chord11_dual', 'five/mixed/triple',
             'seven/characters', 'oddsmall/check_identities']

    def job(name):
        f = root / (name + '.py')
        run([sys.executable,'-B',f], f.parent, out/(f.stem+'.txt'))

    parallel(files, job, min(args.jobs, 3))
    check((out/'check_identities.txt').read_text().strip() == 'identities verified',
          'sixth-order identities')
    chars = (out/'characters.txt').read_text().splitlines()
    trivial = [s for s in chars if re.match(r'^\d+ 0 ',s)]
    check(trivial == [
        '3 0 [(1, 2), (2, 1)]',
        '6 0 [(2, 3), (3, 2), (3, 4), (4, 3)]',
        '6 0 [(2, 1), (2, 5), (3, 2), (3, 4), (4, 1), (4, 5)]',
        '6 0 [(1, 2), (1, 5), (2, 1), (4, 5), (5, 1), (5, 4)]',
    ], 'R=1 character types')
    (out/'python.txt').write_text(''.join(name+' ok\n' for name in files))


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True, help='new directory for logs')
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--part', choices=('all','cpp','python','positive'), default='all')
    checks = p.add_mutually_exclusive_group()
    checks.add_argument('--fast', action='store_true', help='omit UBSan')
    checks.add_argument('--asan', action='store_true', help='add AddressSanitizer')
    p.add_argument('--cxx', default=os.environ.get('CXX','c++'))
    a = p.parse_args()
    check(a.jobs>0,'jobs')
    out = a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    start = monotonic()
    if a.part in ('all','python'):
        python(a,out)
    if a.part in ('all','cpp'):
        cpp(a,out)
    if a.part in ('all','positive'):
        cmd = [sys.executable, '-B', here/'positive/replay.py', '--out', out/'positive',
               '--jobs', str(a.jobs), '--cxx', a.cxx]
        if a.fast:
            cmd.append('--fast')
        if a.asan:
            cmd.append('--asan')
        sp.run(cmd,check=True)
    print('success',a.part,round(monotonic()-start,1),'s', flush=True)


if __name__=='__main__':
    main()
