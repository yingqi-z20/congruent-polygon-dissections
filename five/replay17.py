"""Fresh finite checks for the regular 17-gon. Output directory must be new."""
from pathlib import Path
from time import monotonic
import argparse
import os
import re
import subprocess as sp
import sys
import tempfile

from replay13 import HERE, ROOT, algebra, parallel, run, require


def fixed(out, a):
    raw = out / 'raw'
    raw.mkdir(parents=True)
    flags = ['-O3', '-std=c++17', '-ffp-contract=off', '-Wall', '-Wextra', '-D_GLIBCXX_ASSERTIONS']
    if not a.fast:
        flags += ['-fsanitize=undefined', '-fno-sanitize-recover=all']
    with tempfile.TemporaryDirectory(prefix='p17-fixed-') as tmp:
        rot, h3 = Path(tmp)/'rot', Path(tmp)/'h3'
        for exe, source in [(rot, 'orbits.cpp'), (h3, 'h3/verify.cpp')]:
            sp.run([a.cxx, *flags, HERE/source, '-o', exe], check=True)
        run([rot], HERE, raw/'rot.txt', (HERE/'cover.tsv').read_text())
        report = (raw/'rot.txt').read_text().strip()
        require(re.fullmatch(r'covered 212 patterns 18576 intervals \d+ nodes', report), report)
        def band(j):
            run([h3, 17, 16, j, j+1], HERE, raw/f'h3_{j}.txt')
        parallel(range(16), band, a.jobs)
    data = []
    total = 0
    for j in range(16):
        msg = (raw/f'h3_{j}.txt').read_text()
        rows = msg.splitlines()
        m = re.fullmatch(rf'n=17 v={j}/16 boxes ([1-9]\d*) +certificates \d+ +cpu [0-9.]+', rows[0].strip())
        require(m and len(rows) == 2, msg)
        total += int(m[1])
        data.append(msg)
    (out/'h3.txt').write_text(''.join(data))
    report += f'\nh3 bands 16 leaves {total} unresolved 0\n'
    (out/'summary.txt').write_text(report)
    print(report, end='')


def main():
    require(__debug__, 'run with assertions enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--cxx', default=os.environ.get('CXX', 'c++'))
    parts = ('python', 'fixed', 'ap', 'offset', 'direct', 'mixed')
    p.add_argument('--part', choices=('all', *parts), default='all')
    p.add_argument('--fast', action='store_true', help='omit UBSan')
    a = p.parse_args()
    require(a.jobs > 0, 'jobs')
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    start = monotonic()
    for part in parts:
        if a.part not in ('all', part):
            continue
        if part == 'python':
            # Reuse the common tests. verify_direct13 in this suite is supplemental.
            algebra(out/part, a)
            run([sys.executable, '-B', HERE/'seventeen/constants.py'], ROOT, out/part/'constants.txt')
        elif part == 'fixed':
            fixed(out/part, a)
        else:
            opt = ['--jobs', str(a.jobs), '--out', out/part, '--cxx', a.cxx]
            if a.fast:
                opt.append('--fast')
            cmd = ([HERE/'seventeen/bands.py', part] if part in ('ap','offset') else
                   [HERE/'seventeen/replay.py'] + (['--direct'] if part == 'direct' else []))
            sp.run([sys.executable, '-B', *cmd, *opt], check=True)
        print('passed', part, round(monotonic()-start, 2), 's', flush=True)


if __name__ == '__main__':
    main()
