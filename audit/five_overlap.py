"""Source screen for the five-part release. See PRIOR-ART.md for its scope.
Usage: python3 -B audit/five_overlap.py /path/to/archives
The reference side is indexed so that the generated Lean source can be streamed.
"""
from collections import Counter, defaultdict
import hashlib
from pathlib import Path
import sys
import tarfile

from compare import runs, ROOT, SOURCES, TEXT

versions = {**SOURCES, 'dtqnow': '90d3b09226c2cd14642e6bd63b04531fb8e2acf4'}
paths = ('heptagon5', 'five', 'oddsmall', 'concrete/sector_examples')


def main(directory):
    exact, windows = defaultdict(set), defaultdict(set)
    for name, rev in versions.items():
        count = blocks = 0
        with tarfile.open(directory / (name + '.tar.gz'), 'r:gz') as archive:
            if archive.pax_headers.get('comment') != rev:
                raise ValueError(name)
            for entry in archive:
                if not entry.isfile() or not entry.size:
                    continue
                data = archive.extractfile(entry).read()
                label = name + '/' + entry.name.split('/', 1)[1]
                exact[hashlib.sha256(data).digest()].add(label)
                count += 1
                if Path(entry.name).suffix in TEXT:
                    for block in runs(data):
                        windows[block].add(label)
                        blocks += 1
        print(name, rev, count, 'nonempty files', blocks, 'windows')
    n = m = 0
    shared = Counter()
    for folder in paths:
        for p in sorted((ROOT / folder).rglob('*')):
            if not p.is_file() or set(p.parts) & {'.lake','.git','.venv','__pycache__'}:
                continue
            data = p.read_bytes()
            if not data:
                continue
            n += 1
            rel = str(p.relative_to(ROOT))
            for label in sorted(exact.get(hashlib.sha256(data).digest(), ())):
                print('identical', label, rel)
            if p.suffix in TEXT:
                for block in runs(data):
                    m += 1
                    for label in windows.get(block, ()):
                        shared[(rel, label)] += 1
    print('Local', n, 'nonempty files', m, 'windows')
    for (rel, label), count in sorted(shared.items()):
        print('match', count, rel, label)


if __name__ == '__main__':
    main(Path(sys.argv[1]))
