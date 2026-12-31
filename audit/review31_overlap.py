"""Screen the listed manuscripts and source files, including internal reuse.

Run in a git checkout with the previous release available, passing a
directory containing the four pinned source archives. Nothing is extracted.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tarfile

from compare import ROOT, SOURCES, TEXT, runs

PREVIOUS = 'ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf'
SOURCES = dict(SOURCES, dtq='7d051b8f42f3624cbc310ce7bf584a1732cc9031')
CODE = TEXT | {'.inc', '.cjs'}


def previous():
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=ROOT)
    roots = 'five oddsmall families hexagon octagon pent6 triangle7 even6 concrete odd8 seven audit heptagon5/formal decidability triangle_more'.split()
    names = git('ls-tree', '-rz', '--name-only', PREVIOUS, '--', *roots).decode().split('\0')
    paths = sorted(n for n in names if Path(n).suffix in CODE)
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=ROOT, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as p:
        for n in paths:
            p.stdin.write((PREVIOUS + ':' + n + '\n').encode())
            p.stdin.flush()
            _, kind, size = p.stdout.readline().split()
            if kind != b'blob':
                raise ValueError(n)
            yield n, p.stdout.read(int(size))
            if p.stdout.read(1) != b'\n':
                raise ValueError(n)
        p.stdin.close()
        if p.wait():
            raise ValueError('git cat-file')


def main(folder):
    exact, windows = defaultdict(set), defaultdict(Counter)
    inputs = (ROOT/'audit/review31-inputs.txt').read_text().splitlines()
    for n in inputs:
        data = (ROOT/n).read_bytes()
        if not data or Path(n).suffix not in CODE:
            raise ValueError(n)
        exact[sha256(data).digest()].add(n)
        for k in runs(data):
            windows[k][n] += 1
    print('Input', len(inputs), 'files', len(windows), 'distinct windows')

    def check(label, files):
        shared = Counter()
        count = blocks = same = 0
        for path, data in files:
            if not data:
                continue
            count += 1
            for n in sorted(exact.get(sha256(data).digest(), ())):
                same += 1
                print('identical', label, n, path)
            if Path(path).suffix in CODE:
                for k in runs(data):
                    blocks += 1
                    for n, freq in windows.get(k, {}).items():
                        shared[n, path] += freq
        print(label, count, 'files', same, 'exact pairs', blocks, 'windows',
              sum(shared.values()), 'matching window pairs across', len(shared), 'file pairs')
        for (name, path), count in sorted(shared.items(), key=lambda v: (-v[1], v[0])):
            print(count, name, path)

    for name, rev in SOURCES.items():
        with tarfile.open(folder/(name+'.tar.gz'), 'r:gz') as ar:
            if ar.pax_headers.get('comment') != rev:
                raise ValueError(name)
            check(name, ((p.name.split('/', 1)[1], ar.extractfile(p).read()) for p in ar if p.isfile()))
    check('previous-project-files', previous())


if __name__ == '__main__':
    main(Path(sys.argv[1]))
