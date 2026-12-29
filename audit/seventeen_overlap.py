"""Compare heptadecagon sources to four fixed public archives and this project's older work.
Usage: python3 -B audit/seventeen_overlap.py DIRECTORY (tar.gz names in PRIOR-ART.md).
No files in the archives are executed or extracted.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import sys
import tarfile

from compare import ROOT, SOURCES, TEXT, runs

REFERENCES = {'dtq17': 'b4cf42126b68741fbbc8308f40350aefddc858c6',
              **{k: SOURCES[k] for k in ('4454', 'kermanx', 'kuyanov')}}


def main(directory):
    inputs = [ROOT/'five/十七边形.md', ROOT/'five/replay17.py',
              *sorted((ROOT/'five/seventeen').glob('*')),
              ROOT/'复核记录/十七边形/README.md', ROOT/'复核记录/十七边形/grid/README.md',
              ROOT/'audit/seventeen_smt.py', ROOT/'audit/seventeen_sample.py',
              ROOT/'audit/seventeen_records.py']
    exact, windows = defaultdict(set), defaultdict(Counter)
    for p in inputs:
        if p.suffix not in TEXT:
            continue
        data = p.read_bytes()
        name = p.relative_to(ROOT).as_posix()
        exact[sha256(data).digest()].add(name)
        for k in runs(data):
            windows[k][name] += 1
    print('Input', sum(map(len, exact.values())), 'files', len(windows), 'distinct windows')

    def check(label, files):
        count = blocks = 0
        shared = Counter()
        for path, data in files:
            if not data:
                continue
            count += 1
            for name in sorted(exact.get(sha256(data).digest(), ())):
                print('identical', label, name, path)
            if Path(path).suffix in TEXT:
                for k in runs(data):
                    blocks += 1
                    for name, n in windows.get(k, {}).items():
                        shared[name,path] += n
        print(label, count, 'files', blocks, 'windows', sum(shared.values()), 'matching window pairs')
        for (name, path), n in sorted(shared.items()):
            print(n, name, path)

    for name, rev in REFERENCES.items():
        with tarfile.open(directory/(name+'.tar.gz'), 'r:gz') as ar:
            if ar.pax_headers.get('comment') != rev:
                raise ValueError(name)
            check(name, ((p.name.split('/',1)[1], ar.extractfile(p).read()) for p in ar if p.isfile()))
    prev = [p for d in ('five/thirteen','five/mixed','five/positive','oddsmall')
            for p in sorted((ROOT/d).rglob('*')) if p.is_file() and p.suffix in TEXT
            and not set(p.parts) & {'.lake','.git','__pycache__','.venv'}]
    prev.extend([ROOT/'five/replay13.py', ROOT/'five/replay11.py'])
    check('previous-project-code', ((p.relative_to(ROOT).as_posix(), p.read_bytes()) for p in prev))


if __name__ == '__main__':
    main(Path(sys.argv[1]))
