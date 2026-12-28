"""Export and recheck the 13-gon box trees with separate C++ verifiers.

The stream of each case is checked before disposal. --keep stores the
streams in OUT/trees for replay with --read-dir OUT/trees.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from math import gcd
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
PARTS = ('h3', 'ap', 'offset')
CASES = {
    'h3': [()],
    'ap': [(h, s, b, j) for h in range(9, 39, 3) for b in range(1+(h % 6 == 0))
           for s in range(1, (h+1)//2) if gcd(s, h) == 1 for j in range(16)],
    'offset': [(b, j) for b in range(2) for j in range(64)]
}
COLUMNS = {
    'ap': ('h step beta band leaves step_cut tree_cut vertex_cut trees contacts used obs '
           'inside planes tests depth path corner_cut cells'),
    'offset': ('beta band leaves shape single refined paired used centers gates trees obs '
               'gate_pairs envelopes planes tests ratios depth path'),
}
SPECIAL = {(9, 1, 0, 3): 0, (12, 1, 1, 14): 1}


def require(ok, *details):
    if not ok:
        raise RuntimeError(*details)


def search_args(part, key):
    if part == 'ap':
        return [SPECIAL[key]] if key in SPECIAL else [13, *key]
    if part == 'h3':
        return [13, 16]
    b, j = key
    return [13, b, 64, j, j+1]


def inspect(part, key, log, report):
    source = log.splitlines() if log else []
    out = report.splitlines()
    if part == 'h3':
        require(len(out) == 19, part, out)
        if log is not None:
            require(len(source) == 32, part, source[:2])
        for j, line in enumerate(out[:16]):
            m = re.fullmatch(rf'band {j} leaves (\d+) centroid \d+ lists (\d+) used \d+', line)
            require(m, line)
            if source:
                require(re.fullmatch(rf'n=13 v={j}/16 boxes {m[1]} +certificates {m[2]} +cpu [0-9.]+',
                                     source[2*j].strip()), line, source[2*j])
        return report
    if part == 'ap':
        require(len(out) == 2 and tuple(map(int, out[0].split())) == key[:3], part, key, out)
        h, s, b, j = key
        row = tuple(map(int, out[1].split()))
        require(len(row) == 16 and row[0] == j and row[1] == sum(row[2:5])+row[14]
                and (not row[14] or key in SPECIAL), key, row)
        if log is not None:
            start = (f'n=13 h={h} step={s} beta={b} v={j}/16 boxes={row[1]} '
                     f'certificates={row[5]+row[6]+row[14]} ')
            require(len(source) == 1 and log.startswith(start), key, log, start)
        return (h, s, b, *row)
    row = tuple(map(int, report.split()))
    require(len(row) == 19 and row[:2] == key and row[2] == sum(row[3:7]), key, report)
    if log is not None:
        start = f'n=13 beta={key[0]} a={key[1]}/64 leaves={row[2]} made={sum(row[8:11])} unresolved=0 '
        require(len(source) == 2 and log.startswith(start)
                and source[1].startswith(f'dual {row[5]+row[6]} '), key, log, start)
    return row


def audit(part, key, build, args):
    name = '-'.join(map(str, [part, *key]))+'.txt'
    with TemporaryDirectory(dir=build) as tmp:
        work = Path(tmp)
        log = None
        if args.read_dir:
            tree = args.read_dir/name
        else:
            tree = work/'tree.txt'
            proc = sp.run([build/(part+'_write'), *map(str, search_args(part, key))],
                          cwd=work, text=True, capture_output=True)
            require(proc.returncode == 0, name, proc.stderr[-2048:])
            log = proc.stdout
        with tree.open('rb') as f:
            proc = sp.run([build/(part+'_check')], stdin=f, text=True, capture_output=True)
        require(proc.returncode == 0 and not proc.stderr, name, proc.stderr[-2048:], proc.stdout[-512:])
        result = inspect(part, key, log, proc.stdout)
        h = sha256()
        with tree.open('rb') as f:
            for block in iter(lambda: f.read(1 << 20), b''):
                h.update(block)
        if args.keep:
            tree.replace(args.out/'trees'/name)
        return result, h.hexdigest()+'  '+name


def run(part, args):
    out = args.out/part
    out.mkdir()
    start = monotonic()
    options = [args.cxx, '-O3', '-ffp-contract=off', '-std=c++17', '-Wall', '-Wextra',
               '-D_GLIBCXX_ASSERTIONS', '-fno-sanitize-recover=all',
               '-fsanitize=address,undefined' if args.asan else '-fsanitize=undefined']
    cases = CASES[part]
    with TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp)
        sp.run([*options, HERE/(part+'.cpp'), '-o', work/(part+'_check')], check=True)
        if not args.read_dir:
            import sys
            sys.path.insert(0, str(HERE))
            import export
            export.build(part, work, options)
        with ThreadPoolExecutor(args.jobs) as pool:
            futures = {pool.submit(audit, part, k, work, args): i for i, k in enumerate(cases)}
            results = [None]*len(cases)
            for n, f in enumerate(as_completed(futures), 1):
                try:
                    results[futures[f]] = f.result()
                except Exception:
                    for g in futures:
                        g.cancel()
                    raise
                if n % (64 if part == 'ap' else 10) == 0 or n == len(cases):
                    print(part, n, '/', len(cases), round(monotonic()-start, 2), 's', flush=True)
    (out/'trees.sha256').write_text(''.join(digest+'\n' for row, digest in results))
    if part == 'h3':
        summary = results[0][0]
    else:
        keys = COLUMNS[part].split()
        rows = [row for row, digest in results]
        (out/'bands.tsv').write_text('\t'.join(keys)+'\n'+''.join(
            '\t'.join(map(str, row))+'\n' for row in rows))
        summary = 'bands '+str(len(cases))+'\n'
        for j in range(keys.index('leaves'), len(keys)):
            fn = max if keys[j] in ('depth', 'path') else sum
            summary += keys[j]+' '+str(fn(row[j] for row in rows))+'\n'
    (out/'summary.txt').write_text(summary)
    print(summary, end='', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--part', choices=(*PARTS, 'all'), default='all')
    p.add_argument('--cxx', default='c++')
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--asan', action='store_true')
    g = p.add_mutually_exclusive_group()
    g.add_argument('--keep', action='store_true')
    g.add_argument('--read-dir', type=Path)
    a = p.parse_args()
    require(len(set(CASES['ap'])) == len(CASES['ap']) == 1120 and
            len(set(CASES['offset'])) == len(CASES['offset']) == 128 and a.jobs > 0, 'arguments')
    a.out = a.out.resolve()
    a.out.mkdir(exist_ok=False, parents=True)
    if a.keep:
        (a.out/'trees').mkdir()
    for part in PARTS if a.part == 'all' else [a.part]:
        run(part, a)


if __name__ == '__main__':
    main()
