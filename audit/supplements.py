"""Read a release ZIP and optionally restore the exact files needed by the checkers.

Usage: python3 -B audit/supplements.py [--install] file.zip [other.zip ...]
Only paths and SHA-256 values listed in supplemental-files.sha256 are installable.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def manifest(name):
    rows = (HERE / name).read_text().splitlines()
    return {p: h for h, p in (row.split('  ', 1) for row in rows)}


def digest(path):
    h = sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def verify(archive, install):
    known = manifest('progress-20261230.sha256')
    label = {v: k for k, v in known.items()}.get(digest(archive))
    if not label:
        raise ValueError(f'Unknown release file or digest mismatch: {archive}')
    spec = {'five-positive.zip': ('hexagon/', 5),
            'octagon-ten-trees.zip': ('octagon/', 117),
            'nonagon-five.zip': ('-', 0)}
    prefix, count = spec[label]
    targets = {n: h for n, h in manifest('supplemental-files.sha256').items() if n.startswith(prefix)}
    if len(targets) != count:
        raise ValueError('Unexpected payload inventory')
    with ZipFile(archive) as z:
        names = z.namelist()
        base = '' if label == 'octagon-ten-trees.zip' else names[0].split('/', 1)[0] + '/'
        table = base + ('OCTAGON.sha256' if not base else 'SHA256SUMS.txt')
        lines = z.read(table).decode().splitlines()
        checks = {n: h for h, n in (row.split('  ', 1) for row in lines)}
        if (len(names) != len(set(names)) or len(checks) != len(lines)
                or set(names) != {base + key for key in checks} | {table}):
            raise ValueError('Archive inventory mismatch')
        for n, h in checks.items():
            if sha256(z.read(base + n)).hexdigest() != h:
                raise ValueError(n)
        missing = []
        for n, h in targets.items():
            p = ROOT / n
            if not p.resolve().is_relative_to(ROOT) or checks.get(n) != h:
                raise ValueError(n)
            if not p.exists():
                missing.append(n)
            elif digest(p) != h:
                raise ValueError(f'Local file differs, will not overwrite: {n}')
        if install:
            for n in missing:
                p = ROOT / n
                p.parent.mkdir(parents=True, exist_ok=True)
                with p.open('xb') as f:
                    f.write(z.read(base + n))
                if digest(p) != checks[n]:
                    raise ValueError(n)
        print(label, len(checks), 'entries verified,', count, 'data files,',
              len(missing) if install else 0, 'installed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--install', action='store_true', help='Restore only missing mesh and tree files')
    parser.add_argument('archives', type=Path, nargs='+')
    args = parser.parse_args()
    for archive in args.archives:
        verify(archive, args.install)
