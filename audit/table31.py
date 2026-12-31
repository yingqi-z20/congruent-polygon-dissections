"""Compare the published local pending cells with dtq1997 at 7d051b8."""
from collections import Counter
import csv
from hashlib import sha1
from math import gcd
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
BLOB = '96ddad37180075f2db1ea8dacfc6ecaba7aea1e0'
OLDER = 'ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf'


def check(file):
    if not __debug__:
        raise RuntimeError('Do not disable assertions')
    raw = file.read_bytes()
    assert sha1(b'blob %d\0' % len(raw) + raw).hexdigest() == BLOB
    cells = {}
    for g in ET.fromstring(raw).findall('.//{*}g'):
        use = g.find('{*}use')
        if use is None or 'data-n' not in use.attrib:
            continue
        n, k = (int(use.attrib['data-' + x]) for x in 'nk')
        assert (n, k) not in cells
        title = g.findtext('{*}title', default='')
        desc = g.findtext('{*}desc', default='')
        tag = use.attrib['{http://www.w3.org/1999/xlink}href'].removeprefix('#case-')
        assert title.startswith(f'n = {n}, k = {k} '), (n,k,title)
        cells[n,k] = tag, title, desc
    assert set(cells) == {(n,k) for n in range(1,31) for k in range(1,31)}
    with (ROOT/'待解.csv').open(encoding='utf-8-sig', newline='') as f:
        rows = {(int(a), int(b)): note for a,b,_,_,_,note,*_ in list(csv.reader(f))[1:]}
    assert len(rows) == 505
    labels = Counter(cells[x][0] for x in rows)
    positive = {x for x in rows if cells[x][0]=='plus'}
    flagged = {x for x in rows if '上游题表另列可分候选，待核。' in rows[x]}
    assert flagged == positive == {(5,6)} | {x for x in rows if gcd(*x) > 1}
    assert len(positive) == 97
    assert {x for x in rows if cells[x][0]=='minus'} == {(19,5)}
    assert OLDER in cells[19,5][2] and '待核' in cells[19,5][1]
    assert all(OLDER in cells[x][2] for x in [(10,16),(10,18),(10,28),(15,16),(30,26),(17,5)])
    assert all(cells[x][0]=='unknown' for x in [(3,7),(9,5),(23,5),(29,5)])
    assert labels == {'unknown':407, 'plus':97, 'minus':1}, labels
    print('SVG', BLOB, len(cells), 'cells')
    print('Pending', len(rows), sorted(labels.items()))
    print('97 plus labels match local notes. (19,5) cites', OLDER)


if __name__ == '__main__':
    check(Path(sys.argv[1]))
