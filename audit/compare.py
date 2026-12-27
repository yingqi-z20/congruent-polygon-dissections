"""Limited overlap screen against four public GitHub source archives (tar.gz).

Usage: python3 audit/compare.py <archive-directory>
The names of the four files are listed in SOURCES. Nothing is downloaded or
extracted. A negative match is not a mathematical priority determination.
"""
from collections import Counter
import hashlib
from pathlib import Path
import re
import sys
import tarfile

SOURCES = {
    "dtq": "cca097a75c1275f8a2d561c9a6cfe4070d8b05ca",
    "4454": "58164fb0e1e9445e7ec496ec8349800b1ea84c4a",
    "kermanx": "b5f1b1c66081ce1ae2e5576de67c051e032a8951",
    "kuyanov": "af5fbe3f1d1d77409af27975aac7d7d352e063c1",
}
ROOT = Path(__file__).resolve().parents[1]
TEXT = {'.md', '.py', '.cpp', '.cc', '.c', '.h', '.hpp', '.lean', '.tex', '.html', '.js', '.sh'}
DOCUMENTS = {'concrete', 'odd8', 'decidability', 'triangle_more', 'triangle7',
             'even6', 'oddsmall', 'octagon', 'hexagon', 'pent6', 'families', 'post', 'seven', 'five', 'heptagon5'}


def runs(data):
    lines = [re.sub(rb'\s+', b'', ln) for ln in data.splitlines()]
    lines = [ln for ln in lines if ln]
    for i in range(len(lines)-5):
        block = b'\n'.join(lines[i:i+6])
        if len(block) >= 150:
            yield hashlib.sha256(block).digest()


def main(directory):
    files, blocks = {}, {}
    for folder in sorted(DOCUMENTS):
        for file in sorted((ROOT/folder).rglob('*')):
            if not file.is_file() or set(file.parts) & {'.lake', '.git', '__pycache__', '.venv'}:
                continue
            name = file.relative_to(ROOT).as_posix()
            data = file.read_bytes()
            if data:
                files.setdefault(hashlib.sha256(data).digest(), set()).add(name)
            if file.suffix in TEXT:
                for block in runs(data):
                    blocks.setdefault(block, set()).add(name)
    print("Local distinct nonempty files and source windows:", len(files), len(blocks))
    for repo, revision in SOURCES.items():
        shared = Counter()
        count = same = windows = matches = 0
        with tarfile.open(directory/(repo+'.tar.gz'), 'r:gz') as tar:
            if tar.pax_headers.get('comment') != revision:
                raise ValueError('unexpected archive revision for ' + repo)
            for item in tar:
                if not item.isfile() or not item.size:
                    continue
                data = tar.extractfile(item).read()
                count += 1
                digest = hashlib.sha256(data).digest()
                if digest in files:
                    same += 1
                    print('identical', item.name, sorted(files[digest]))
                if Path(item.name).suffix not in TEXT:
                    continue
                for block in runs(data):
                    windows += 1
                    if block in blocks:
                        matches += 1
                        for name in blocks[block]:
                            shared[(item.name.split('/', 1)[-1], name)] += 1
        for (origin, path), n in sorted(shared.items()):
            print('file pair:', n, origin, '=>', path)
        print(repo, count, 'files,', same, 'identical,', windows, 'windows,', matches, 'shared')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
