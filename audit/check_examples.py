"""Rebuild the interactive figures and reject corrupt copies of both examples."""
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1] / 'concrete'


def main():
    if not __debug__:
        sys.exit('Keep assertions enabled.')
    crosscheck = runpy.run_path(str(ROOT / 'crosscheck.py'))['audit']
    with TemporaryDirectory() as directory:
        work = Path(directory)
        shutil.copyfile(ROOT / 'viewer.template.html', work / 'viewer.template.html')
        bad = work / 'changed.txt'
        for n in (10, 12):
            folder = ROOT / f'{n}-14'
            clone = work / folder.name
            clone.mkdir()
            for filename in ('view.py', 'check.py', 'polygons.txt'):
                shutil.copyfile(folder / filename, clone / filename)
            subprocess.run([sys.executable, '-B', 'view.py'], check=True, cwd=clone)
            if (folder/'index.html').read_text() != (clone/'index.html').read_text():
                raise ValueError(f'{n} viewer differs')
            verify = runpy.run_path(str(folder / 'check.py'))['audit']
            rows = (folder / 'polygons.txt').read_bytes().splitlines()
            for kind, data in [('missing', rows[1:]), ('duplicate', rows + rows[:1])]:
                bad.write_bytes(b'\n'.join(data) + b'\n')
                for method, check in [('endpoints', verify),
                                      ('triangles', lambda p: crosscheck(n, p))]:
                    try:
                        check(bad)
                    except ValueError as error:
                        print(n, kind, method, 'rejected:', error)
                    else:
                        raise ValueError(f'{n} {kind} accepted by {method}')
        shutil.copyfile(ROOT / 'figure.py', work / 'figure.py')
        subprocess.run([sys.executable, '-B', 'figure.py'], check=True, cwd=work)
        if (ROOT/'fourteen.svg').read_text() != (work/'fourteen.svg').read_text():
            raise ValueError('SVG differs. Check Python version and rounding.')
    print('Both viewers and the SVG reproduced. All eight negative checks passed.')


if __name__ == '__main__':
    main()
