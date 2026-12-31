"""Compare the Lean certificate inventory with the original (9,24) calculation.

Uses only the original manuscript's chamber construction and arithmetic.
Reads the tables and packed IDs without importing the Lean code generator.
This does not evaluate Lean or prove the record cancellation theorem.
"""
from collections import Counter
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ORIGINAL = ROOT/'odd8/nine24'
DATA = ROOT/'existence/Existence/Nine/Data'
sys.path.insert(0, str(ORIGINAL))
import verify as geom


def table(prefix, size):
    """Read every leaf and check its interval of indices."""
    def read(words, lo, hi):
        word = next(words)
        if word == 'bif':
            assert [next(words), next(words)] == ['Nat.blt', 'c']
            pivot = int(next(words))
            assert lo < pivot < hi and next(words) == 'then'
            yield from read(words, lo, pivot)
            assert next(words) == 'else'
            yield from read(words, pivot, hi)
        else:
            assert hi == lo + 1
            yield int(word)

    def body(filename):
        text = (DATA / (filename+'.lean')).read_text().split(': Nat :=', 1)[1]
        return iter(text.split('end Existence.')[0].replace('(', ' ').replace(')', ' ').split())

    dispatch = list(body(prefix))
    assert dispatch[:5] == ['bif', 'Nat.blt', 'c', str(size), 'then']
    assert dispatch[-2:] == ['else', '0']
    chunks = (size + 1023)//1024
    # Check that each table selects a block on its exact 1024-element range.
    code = ' '.join(dispatch[5:-2])
    for i in range(chunks):
        code = code.replace(f'{prefix}_{i} c', str(i))
    code = re.sub(r'Nat\.blt c (\d+)', lambda m: scaled_index(int(m[1])), code)
    order = iter(code.split())
    assert list(read(order, 0, chunks)) == list(range(chunks))
    assert next(order, None) is None
    for i in range(chunks):
        data = body(prefix + str(i))
        yield from read(data, 1024*i, min(1024*(i+1), size))
        assert next(data, None) is None


def scaled_index(value):
    assert value % 1024 == 0
    return 'Nat.blt c ' + str(value//1024)


def inventory(which, pieces, expected):
    # Each record stores the cell, edge, displacement label and endpoint bit.
    chunks = DATA/'Chunks'
    names = {f'{which}{i}.lean' for i in range(pieces)}
    assert names == {p.name for p in chunks.glob(which+'*.lean')}
    count = 0
    for i in range(pieces):
        text = (chunks/f'{which}{i}.lean').read_text()
        word, = re.findall(rf'def {which}Ids{i} : Nat := (\d+)', text)
        length, = re.findall(rf'Records.unpack 23 8388607 (\d+) {which}Ids{i}\)', text)
        # Each decimal conversion stays below the standard Python digit limit.
        number = 0
        for j in range(0, len(word), 600):
            digits = word[j:j+600]
            number = number * 10**len(digits) + int(digits)
        for _ in range(int(length)):
            number, index = divmod(number, 1 << 23)
            assert expected[index], (which, i, index)
            expected[index] = 0
            count += 1
        assert not number
    assert not any(expected)
    print(which, count, 'unique endpoints in', pieces, 'chunks')
    return count


def main():
    if not __debug__:
        raise ValueError('Checks require enabled assertions')
    polygons = geom.chambers()
    rows = [list(map(int, row.split())) for row in (ORIGINAL/'weights.txt').read_text().splitlines()]
    n = len(rows)
    assert len(polygons) == n == 10522
    vertices = list(table('TabV', n+2))
    weights = list(table('TabW', n))
    assert len(vertices) == n+2 and len(weights) == n
    src = bytearray((n+2)*512)
    tgt = bytearray(len(src))
    certs = Counter()
    for c, polygon in enumerate(polygons):
        word = vertices[c]
        assert word % 16 == len(polygon)
        for k, (p, (turn, parity, _)) in enumerate(polygon):
            point = tuple(((word >> (4+60*k+10*j)) & 1023)-512 for j in range(6))
            assert point == tuple(p)
            assert (word >> (484+5*k)) & 31 == 16*(parity == 1) + turn % 9
            index = 512*c + 64*k
            src[index:index+2] = b'\1\1'
        row = rows[c]
        assert len(row) == 18
        for h, amount in enumerate(row):
            assert ((weights[c] >> (15*h)) & 32767) == amount
            code = (weights[c] >> (270+4*h)) & 15
            certs[code] += 1
            if amount:
                assert code == 0
                for k in range(len(polygon)):
                    index = 512*c + 64*k + 2*h
                    tgt[index:index+2] = b'\1\1'
                continue
            assert 1 <= code <= 10
            for p, _ in polygon:
                q = geom.add(p, geom.DIRECTIONS[h])
                if code == 10:
                    assert all(geom.sign(geom.sub(geom.rot(j,q), geom.C)) <= 0 for j in range(9))
                else:
                    assert geom.sign(geom.add(geom.rot(code-1,q), geom.mul(2,geom.C))) <= 0
    assert (certs[0], certs[10], sum(certs.values())) == (121703, 49857, n*18)
    print(n, 'chambers;', certs[0], 'positive;', sum(certs[j] for j in range(1,10)),
          'outer and', certs[10], 'inner zero certificates')
    # The two reference regions contribute the annular quadrilateral and sector triangle.
    for bitset, c, m in ((tgt,n,4), (src,n+1,3)):
        assert vertices[c] % 16 == m
        for k in range(m):
            index = 512*c + 64*k
            bitset[index:index+2] = b'\1\1'
    assert inventory('src', 18, src) == 72478
    assert inventory('tgt', 205, tgt) == 838684
    print('Certificate inventory verified.')


if __name__ == '__main__':
    main()
