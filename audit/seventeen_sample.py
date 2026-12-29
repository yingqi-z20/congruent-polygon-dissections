"""Rebuild mixed seeds and selected AP and offset bands from scratch.
Run from any directory with Python 3.10+ and a C++17 compiler with __int128.
This supplements the full driver, five/replay17.py.
"""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'five/seventeen'
RECORD = ROOT / '复核记录/十七边形'


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def compile_check(source, path, *flags):
    subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', '-ffp-contract=off',
                    '-D_GLIBCXX_ASSERTIONS', '-fsanitize=undefined', '-fno-sanitize-recover=all',
                    *flags, str(source), '-o', str(path)], check=True)


def run(exe, *args):
    p = subprocess.run([exe, *map(str, args)], capture_output=True, text=True)
    require(p.returncode == 0 and not p.stderr, (args, p.returncode, p.stderr[:300]))
    return p.stdout


def seeds(exe):
    compile_check(SRC/'sweep.cpp', exe)
    forms = run(exe, 'forms')
    require(forms == (RECORD/'mixed/forms.txt').read_text(), 'mixed forms')
    keys = sorted({tuple(map(int, x.split()[:2])) for x in forms.splitlines()})
    require(len(keys) == 56, 'group count')
    data = []
    for j, d in keys:
        p = subprocess.run([exe, str(j), str(d), 'seed', '3', '0', '32', '175', '-1', '0', '6'],
                           capture_output=True, text=True)
        rows = p.stdout.splitlines()
        summary = rows.pop()
        require(p.returncode == int(bool(rows)) and not p.stderr and
                summary.startswith(f'scan {j} {d} idx -1 ') and
                f' open {len(rows)} cpu ' in summary, (j, d))
        data.extend(f'{j} {d} -1 {row}\n' for row in rows)
    require(''.join(data).encode() == (RECORD/'mixed/stage0.txt').read_bytes(), 'mixed seed output')
    print('Mixed seed', len(keys), 'groups', len(data), 'rows identical', flush=True)


def progressions(exe):
    compile_check(SRC/'ap17.cpp', exe)
    archive = (RECORD/'ap/ap.txt').read_text().splitlines()
    count = total = 0
    for h in range(9, 51, 3):
        for b in ([0, 1] if h % 6 == 0 else [0]):
            text = run(exe, h, 1, b, 0).rstrip('\n')
            require(archive.count(text) == 1, (h,b,text))
            count += 1
            total += int(re.search(r'boxes=(\d+)', text)[1])
    print('AP step 1 band 0', count, 'bands', total, 'leaves identical', flush=True)


def offsets(exe):
    compile_check(SRC.parent/'offset/cover.cpp', exe)
    archive = (RECORD/'offset/offset.txt').read_text()

    def stripped(s):
        return re.sub(r' cpu [0-9.]+\n', '\n', s)

    for b, n in [(0, 64), (1, 128)]:
        text = run(exe, 17, b, n, 0, 1)
        require(text.startswith(f'n=17 beta={b} a=0/{n} ') and len(text.splitlines()) == 2 and
                stripped(archive).count(stripped(text)) == 1, (b, text))
        print('Offset beta', b, 'band 0', re.search(r'leaves=(\d+)', text)[1],
              'leaves identical except timing', flush=True)

    # Read the unprinted counters after an unmodified Solver::run, using
    # a separate entry point. Check the first beta=0 band against the log.
    wrapper = exe.with_suffix('.cpp')
    wrapper.write_text('''#define main original_entry
#include "cover.cpp"
#undef main
int main() {
    Solver s(17,0);
    s.run(0,64);
    printf("%lld %lld\\n", (long long)s.ok[1], (long long)s.visits[1]);
    return s.open ? 1 : 0;
}
''')
    diagnostic = exe.with_name('counters')
    compile_check(wrapper, diagnostic, '-I', str(SRC.parent/'offset'))
    head, detail, counts = run(diagnostic).splitlines()
    require(stripped(archive).startswith(stripped(head+'\n'+detail+'\n')), 'diagnostic output')
    missing = int(re.search(r'made=(\d+)', head)[1])-sum(map(int, re.findall(r':(\d+)/', detail)))
    hits, visits = map(int, counts.split())
    require(hits == missing == 44 and visits == 0, 'centroid hits')
    print('Offset beta 0 band 0 unlisted kind 1 hits', hits, 'visits', visits)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        for check in (seeds, progressions, offsets):
            check(Path(tmp)/check.__name__)
