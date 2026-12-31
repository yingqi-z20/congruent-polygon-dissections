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
for pair in ((5, 4), (3, 21), (6, 25), (6, 10), (12, 20), (18, 30)):
    if cells[pair] not in {'yes', 'special'}:
        raise ValueError(pair)
root = Path(__file__).resolve().parents[1]
with (root/'baseline/proofs.csv').open(encoding='utf-8', newline='') as stream:
    proofs = list(csv.DictReader(stream))
pairs = {(int(row['n']),int(row['k'])) for row in proofs}
v1 = {(10,14), (12,14), (9,24), (10,24), (15,40), (21,56)}
if not (len(pairs) == len(proofs) == 35 and v1 <= pairs and
        pairs - cells.keys() == {(15,40), (21,56)}):
    raise ValueError('proof list changed')
for n,k in sorted(pairs):
    if (n,k) in cells and cells[n,k] != 'unknown':
        raise ValueError((n,k))
    if (2*n) % k == 0 or (2*k) % n == 0 or (k%4 == 0 and n%(k//4) == 0):
        raise ValueError(('recheck elementary families',n,k))
    print((n,k), cells.get((n,k),'outside'), 'first edition' if (n,k) in v1
          else 'forum mention' if (n,k) == (15,25) else 'added')
if any(cells[n,5] != 'unknown' for n in (7,11,13,17)):
    raise ValueError('five-part baseline changed')
with (root/'题表.csv').open(encoding='utf-8-sig', newline='') as stream:
    table = list(csv.DictReader(stream))
case = {(int(row['边数 n']), int(row['份数 k'])):row['项目状态'] for row in table}
if len(case) != len(table) or case.keys() != cells.keys() | pairs | {(6,37)}:
    raise ValueError('index keys')
for row in proofs:
    key = int(row['n']),int(row['k'])
    expected = {'coordinates':'精确坐标','existence':'存在性证明稿'}[row['kind']]
    if key == (9,24) and row['kind'] == 'existence':
        expected = 'Lean 已证明可分'
    if case[key] != expected:
        raise ValueError(('index status',key))
for key, flag in cells.items():
    if key in pairs:
        continue
    allowed = {'沿用起始表'} if flag != 'unknown' else (
        {'Lean 已证明不可分'} if key == (7,5) else
        {'不可能性证明稿'} if key in {(11,5),(13,5),(17,5)} else {'未解','未解有记录'})
    if case[key] not in allowed:
        raise ValueError(('index status',key))
left = {key for key in cells if case[key].startswith('未解')}
with (root/'待解.csv').open(encoding='utf-8-sig', newline='') as stream:
    todo = list(csv.DictReader(stream))
if len(left) != 505 or len(todo) != 505 or left != {
        (int(x['边数 n']),int(x['份数 k'])) for x in todo}:
    raise ValueError('open list')
print('Positive cases: 6 carried over, 29 added. None satisfy the tested families.')
print('840 cells verified, including the six controls. 505 open under the draft classification.')
