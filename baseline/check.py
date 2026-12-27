"""Verify the scope, status totals and selected cells in an imported table."""
from collections import Counter
import csv
from pathlib import Path
import sys

with Path(sys.argv[1]).open(encoding='utf-8', newline='') as stream:
    rows = list(csv.DictReader(stream))
cells = {(int(r['n']), int(r['k'])): r['status'] for r in rows}
if len(rows) != 840 or set(cells) != {(n, k) for n in range(3, 31) for k in range(1, 31)}:
    raise ValueError('range or multiplicity changed')
if Counter(cells.values()) != Counter(yes=225, special=56, no=17, unknown=542):
    raise ValueError('status totals changed')
for pair in ((10, 14), (12, 14), (9, 24), (10, 24), (15, 40), (21, 56)):
    status = cells.get(pair, 'out of range')
    print(pair, status)
    if status != ('out of range' if pair[1] > 30 else 'unknown'):
        raise ValueError(pair)
for pair in ((5, 4), (3, 21), (6, 25), (6, 10), (12, 20), (18, 30)):
    if cells[pair] not in {'yes', 'special'}:
        raise ValueError(pair)
print('840 cells verified, including the six positive controls.')
