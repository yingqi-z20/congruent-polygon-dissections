"""Run certificate checks in their own folders. Python 3.10+, no network."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
with (ROOT / 'baseline/proofs.csv').open(encoding='utf8', newline='') as src:
    flows = [row['directory'] + '/' + script for row in csv.DictReader(src)
             if row['kind'] == 'existence' for script in row['checks'].split()]
if len(set(flows)) != 54:
    raise ValueError('Check the proof manifest for missing or duplicate checks.')

SUITES = {
    'explicit': ['concrete/10-14/check.py', 'concrete/12-14/check.py',
                 'concrete/crosscheck.py'],
    'flows': flows,
    'families': [
        'triangle_more/result/coordinates/tests.py --all-cells',
        'triangle_more/result/double/check.py', 'triangle_more/result/double/tests.py',
        'hexagon/squares.py', 'hexagon/fixed.py', 'octagon/sector/verify.py',
    ],
    'decision': ['decidability/verify.py'],
    'restrictions': [
        'pent6/verify_diameter.py', 'pent6/verify_35.py', 'pent6/verify_d2.py',
        'pent6/verify_m6.py', 'even6/sector/verify.py', 'even6/sector16/verify.py',
        'even6/characters.py', 'even6/flow/verify.py', 'even6/flow/traps.py',
        'hexagon/octagon.py', 'hexagon/octagon_corner.py', 'hexagon/orbits.py',
        'hexagon/lattice.py', 'hexagon/prime3.py', 'oddsmall/verify_gap.py',
        'oddsmall/verify_span.py',
    ],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('group', nargs='?', default='all', choices=['all', *SUITES])
    args = parser.parse_args()
    if not __debug__ or sys.version_info < (3, 10):
        sys.exit("Use Python 3.10 or newer with assertions enabled.")
    env = os.environ.copy()
    env.pop('PYTHONOPTIMIZE', None)
    count = 0
    for name, commands in SUITES.items():
        if args.group not in ('all', name):
            continue
        for command in commands:
            file, *options = command.split()
            script = ROOT / file
            print(f'\n[{name}] {command}', flush=True)
            subprocess.run([sys.executable, '-B', script.name, *options],
                           check=True, cwd=script.parent, env=env)
            count += 1
    print(f'\nPASS | {args.group} | {count} checks. Only the finite steps are tested.')


if __name__ == '__main__':
    main()
