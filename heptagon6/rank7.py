"""Check the quadratic and cubic tangent-cone tests in 平移秩.md.
Python 3.10+, no dependencies. Coordinates are reduced modulo 3.
"""
from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError('Enable assertions')

# Each block lists the seven rows of a 7 by 3 matrix.
PLANES = [
    '101 200 201 202 000 110 122',
    '121 212 012 002 111 200 011',
    '102 220 100 121 011 202 210',
]
PLANES = [[list(map(int, row)) for row in block.split()] for block in PLANES]


def rank(rows):
    pivots = {}
    for row in rows:
        a = [v % 3 for v in row]
        for j in range(len(a)):
            v = a[j]
            if not v:
                continue
            if j not in pivots:
                pivots[j] = [x * v % 3 for x in a]  # v^(-1) = v
                break
            a = [(x - v * y) % 3 for x, y in zip(a, pivots[j])]
    return len(pivots)


def elem(q):
    # Remove the multiple of 1 + r + ... + r^6.
    return tuple((v - q[6]) % 3 for v in q)


def times(u, v):
    return elem([sum(u[j] * v[i-j] for j in range(7)) for i in range(7)])


def dagger(v):
    return elem([v[-i] for i in range(7)])


def act(f, x):
    # Polynomial in S, (S x)_i = x_{i+1}.
    return [[sum(f[j] * x[(i+j) % 7][u] for j in range(7)) % 3
             for u in range(len(x[0]))] for i in range(7)]


FIELD = [v + (0,) for v in product(range(3), repeat=6)]
ONE = (1, 0, 0, 0, 0, 0, 0)
NORM_ONE = [c for c in FIELD if times(c, dagger(c)) == ONE]
M2 = list(combinations_with_replacement(range(3), 2))
M3 = list(combinations_with_replacement(range(3), 3))


def square(x):
    return [x[j] * x[k] * (1 if j == k else 2) for j, k in M2]


def quadratic(x, b, c):
    xx = list(map(square, x))
    zz = list(map(square, act(c, x)))
    return [list(map(sum, zip(*xx)))] + [
        [u - v for u, v in zip(a, d)] for a, d in zip(zz, act(b, xx))
    ]


def cubic(x, t, inv):
    # inv represents L^(-1) on sum-zero and is zero on constants.
    xx = list(map(square, x))
    h = act(inv, xx)
    dt = act([1, 1, 0, 0, 0, 0, 1], act(t, x))
    rows = []
    for i in range(7):
        row = [0] * 10
        for j in range(3):
            row[M3.index((j, j, j))] += dt[i][j]
            for u, pair in enumerate(M2):
                row[M3.index(tuple(sorted(pair + (j,))))] += (
                    x[i][j] * (h[(i+1) % 7][u] - h[i-1][u]))
        rows.append(row)
    for j in range(3):
        row = [0] * 10
        for u, pair in enumerate(M2):
            row[M3.index(tuple(sorted(pair + (j,))))] += sum(v[u] for v in xx)
        rows.append(row)
    return rows


def run():
    for x in PLANES:
        assert len(x) == 7 and rank(x) == 3
        assert all(sum(col) % 3 == 0 for col in zip(*x))
    assert len(NORM_ONE) == 28
    for a, b in [(0, 1), (1, -1), (1, 3)]:
        terms = (0, -a % 7, -b % 7)
        ell = elem([terms.count(i) for i in range(7)])
        ratio = next(v for v in FIELD if times(ell, v) == dagger(ell))
        remaining = [c for c in NORM_ONE if not any(
            rank(quadratic(x, ratio, c)) == 6 for x in PLANES[:2])]
        print('quadratics', (a, b), 'remaining', remaining)
        assert remaining == ([ONE, tuple(2*v for v in ONE)] if b == -1 else [])
    ell = (1, 1, 0, 0, 0, 0, 1)
    inv = next(v for v in FIELD if times(ell, v) == ONE)
    inv = [(v - sum(inv)) % 3 for v in inv]
    assert sum(inv) % 3 == 0
    skew = [v for v in FIELD if dagger(v) == elem([-a for a in v])]
    assert len(skew) == 27
    for t in skew:
        assert any(rank(cubic(x, t, inv)) == 10 for x in PLANES)
    print('cubics: all', len(skew), 'excluded')


if __name__ == '__main__':
    run()
