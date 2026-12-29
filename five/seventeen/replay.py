"""Fresh end-to-end coverage check of all direct or mixed vertex groups.

A row from a stage is mandatory input to the next stage. A group is
specialised to each one of its vertex sets once. The mixed proof uses
check_reduction.py after stage 7. --grid keeps the original two finer
levels for comparison. This driver never resumes from external files.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from time import monotonic


ROOT = Path(__file__).resolve().parent
F = 1 << 20
PERIOD = 17*F
# resolution, local radius, edge samples per side, polytope budget,
# local search budget, gap radius, number of input records per job
PLAN = [
    ('seed', 3, 0, 32, 175, 6, 1),
    (16, 3, 0, 32, 175, 6, 12),
    (32, 3, 4, 40, 190, 6, 5),
    (64, 4, 4, 60, 290, 7, 3),
    (128, 4, 4, 78, 360, 8, 2),
    (256, 5, 8, 105, 480, 10, 1),
    (512, 5, 8, 145, 600, 12, 1),
    (1024, 6, 8, 180, 700, 14, 1),
    (2048, 7, 8, 240, 850, 16, 1),
    (4096, 8, 16, 480, 1100, 18, 1),
]
SCAN = re.compile(r'scan (\d+) (\d+) idx (-?\d+) forms (\d+) jobs (\d+) domains (\d+) '
                  r'trials (\d+) nodes (\d+) probes (\d+) over (\d+) open (\d+) cpu [0-9.e+-]+')


def require(b, *args):
    if not b:
        raise ValueError(*args)


def vertices(direct):
    # Enumerate subsets independently of C++: no assumption of an interval
    # representation until the diameter/open semicircle test has been applied.
    sets = defaultdict(set)
    for e in (0, 1):
        indices = range(e, 34, 2)
        distance = lambda k: min(k, 34-k)
        far = 16+e
        for mask in range(1, 1 << 17):
            x = tuple(k for k in indices if mask >> (k//2) & 1)
            used = set(map(distance, x))
            if e in used or far not in used:
                continue
            if any(min((j-i) % 34, (i-j) % 34) == 16 for i in x for j in x):
                continue
            if not any(all((j-i) % 34 < 17 for j in x) for i in x):
                continue
            y = tuple(k for k in range(e, far+1, 2) if k not in used)
            j = y[-1]
            if j > (3 if direct else 13):
                continue
            d = (max(x)-min(x))//2
            require(7-j//2 <= d <= 7, 'diameter or chain', x)
            sets[j, d].add((x, y))
    require((len(sets),sum(map(len, sets.values()))) == ((6, 16) if direct else (56, 992)), 'vertex groups')
    return sets


def check_forms(exe, out, direct):
    sets = vertices(direct)
    forms = defaultdict(set)
    ids = defaultdict(list)
    lines = sp.check_output([exe, 'forms'], text=True)
    for row in lines.splitlines():
        x, y = row.split(' Y ')
        j, d, k, ell, *xs = map(int, x.split())
        ys = tuple(map(int, y.split()))
        require(xs[0]+xs[-1] == 2*ell and xs == sorted(set(xs)), 'midpoint', row)
        forms[j, d].add((tuple(xs), ys))
        ids[j, d].append(k)
    require(sets == forms, 'incorrect vertex groups')
    for key, group in sets.items():
        require(ids[key] == list(range(len(group))), 'multiplicity', key)
    (out/'forms.txt').write_text(lines)
    return {k: len(x) for k, x in sorted(sets.items())}


def check_row(row):
    raw, angles = row.split(' T ')
    tag, dim, g, *v = raw.split()
    v, t = list(map(int, v)), list(map(int, angles.split()))
    require(tag == 'open' and 0 < int(g) <= PERIOD and v and len(v) % 3 == 0
            and int(dim) == min(len(v)//3-1, 2), row)
    for x, y, z in zip(v[::3], v[1::3], v[2::3]):
        require(0 <= x <= y and z > 0 and x+y <= 17*z, row)
    require(t and len(t) % 2 == 0 and 0 <= t[0] and t[-1] <= PERIOD
            and all(a < b for a, b in zip(t, t[1:])), row)
    return len(t)//2


def tasks(level, data, counts):
    if level == 0:
        for j, d in counts:
            yield (j, d, -1), []
        return
    batch = PLAN[level][-1]
    for (j, d, idx), rows in sorted(data.items()):
        if level == 2:
            require(idx == -1, 'expansion repeated')
            indices = range(counts[j, d])
        else:
            require(idx == -1 if level == 1 else 0 <= idx < counts[j, d], 'bad index')
            indices = [idx]
        for i in indices:
            for n in range(0, len(rows), batch):
                yield (j, d, i), rows[n:n+batch]


def close_mixed(out, jobs, cxx):
    cmd = [sys.executable, '-B', ROOT/'check_reduction.py', out/'stage7.txt',
           '--tail', out/'tail7.txt', '--jobs', str(jobs), '--cxx', cxx]
    target = out/'verified7.txt'
    with target.open('x') as f:
        sp.run(cmd, stdout=f, check=True)
    result = target.read_text().splitlines()[-1]
    require(result == 'verified stage7 3272 rows 6092 bands open 0', result)
    return result


def cover(exe, out, jobs, direct, cxx, grid):
    counts = check_forms(exe, out, direct)
    data, start = {}, monotonic()
    totals = [0]*5
    titles = 'level scale tasks input domains trials nodes probes over open bands sha256'
    with (out/'summary.txt').open('x') as report, ThreadPoolExecutor(jobs) as pool:
        print(titles, file=report)
        for level, (scale, r, edge, cap, steps, gap, batch) in enumerate(PLAN):
            def work(task):
                key, rows = task
                j, d, idx = key
                cmd = [exe, *map(str, (j, d, scale, r, edge, cap, steps, idx, 0, gap))]
                if level:
                    cmd.append('resume')
                proc = sp.run(cmd, input=''.join(row+'\n' for row in rows), text=True,
                              stdout=sp.PIPE, stderr=sp.PIPE)
                lines = proc.stdout.splitlines()
                require(proc.returncode in (0, 1) and lines and not proc.stderr,
                        'failed sweep', cmd, rows[:1], proc.returncode, proc.stderr[:1024])
                stat = SCAN.fullmatch(lines[-1])
                require(stat, lines[-1])
                nums = list(map(int, stat.groups()))
                require(nums[:5] == [*key, 1 if idx >= 0 else counts[j, d], len(rows) or 1],
                        cmd, lines[-1])
                require(nums[-1] == len(lines)-1 and proc.returncode == int(nums[-1] != 0),
                        cmd, lines[-1])
                bands = sum(map(check_row, lines[:-1]))
                return key, nums[5:-1], lines[:-1], bands

            queue = list(tasks(level, data, counts))
            nrows = sum(len(rows) for _, rows in queue)
            expected = sum(len(v)*(counts[j, d] if level == 2 else 1)
                           for (j, d, i), v in data.items())
            require(nrows == expected and queue, level, nrows, expected)
            print('running', level, 'scale', scale, 'tasks', len(queue), 'rows', nrows, flush=True)
            futures = {pool.submit(work, task): n for n, task in enumerate(queue)}
            results = [None]*len(queue)
            for m, result in enumerate(as_completed(futures), 1):
                results[futures[result]] = result.result()
                if m % 500 == 0:
                    print('progress', level, m, '/', len(queue), round(monotonic()-start), 's', flush=True)

            data = defaultdict(list)
            stats = [0]*5
            bands = 0
            groups = defaultdict(lambda: [0]*8)
            for n, (key, metrics, rows, nb) in enumerate(results):
                require(key == queue[n][0], 'task order')
                if rows:
                    data[key].extend(rows)
                stats = [x+y for x, y in zip(stats, metrics)]
                bands += nb
                groups[key] = [x+y for x, y in zip(groups[key], [len(queue[n][1]), *metrics, len(rows), nb])]
            totals = [x+y for x, y in zip(totals, stats)]
            src = ''.join(f'{j} {d} {i} {line}\n' for (j, d, i), rows in sorted(data.items())
                          for line in rows).encode('ascii')
            (out/f'stage{level}.txt').write_bytes(src)
            with (out/f'group{level}.txt').open('x') as f:
                print('j d idx input domains trials nodes probes over open bands', file=f)
                for key in sorted(groups):
                    print(*key, *groups[key], file=f)
            log = [level, scale, len(queue), nrows, *stats, sum(map(len, data.values())),
                   bands, sha256(src).hexdigest()]
            print(*log, file=report, flush=True)
            print('result', *log[:-1], round(monotonic()-start, 2), 's', flush=True)
            if not direct and not grid and level == 7 and data:
                msg = close_mixed(out, jobs, cxx)
                print(msg, file=report, flush=True)
                print(msg, flush=True)
                return
            if not data:
                print('verified groups', len(counts), 'chains', sum(counts.values()), 'totals', *totals, 'open 0', file=report)
                print('verified groups', len(counts), 'chains', sum(counts.values()), 'totals', *totals, 'open 0', flush=True)
                return
    raise RuntimeError('unresolved regions in last stage')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--cxx', default=os.environ.get('CXX', 'c++'))
    p.add_argument('--fast', action='store_true', help='omit UBSan')
    p.add_argument('--source', type=Path, default=ROOT/'sweep.cpp')
    p.add_argument('--direct', action='store_true', help='three orientation-preserving placements')
    p.add_argument('--grid', action='store_true', help='continue the original angle grid without the final reduction')
    a = p.parse_args()
    require(a.jobs > 0, 'jobs')
    a.out.mkdir(exist_ok=False, parents=True)
    options = ['-O3', '-std=c++17', '-ffp-contract=off', '-Wall', '-Wextra',
               '-D_GLIBCXX_ASSERTIONS']
    if a.direct:
        options.append('-DDIRECT=1')
    if not a.fast:
        options += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    with TemporaryDirectory(prefix='p17-angles-') as tmp:
        exe = Path(tmp)/'runner'
        sp.run([a.cxx, *options, a.source, '-o', exe], check=True)
        cover(exe, a.out, a.jobs, a.direct, a.cxx, a.grid)


if __name__ == '__main__':
    main()
