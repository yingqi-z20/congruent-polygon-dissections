"""Independent calculations for 平移秩.md and 十四阶镜轴.md.

Use evaluation of homogeneous forms rather than construction of coefficients.
Do not import the rank, field, recurrence or Fourier routines of the main tests.
"""
from itertools import product, combinations
from math import prod

from rank7 import PLANES

if not __debug__:
    raise RuntimeError('Enable assertions')


def dim(rows, p):
    # Full pivoting. Delete one nonzero row and column at each step.
    a = [[v % p for v in row] for row in rows]
    r = 0
    while a and any(any(row) for row in a):
        u = a.pop(next(i for i, v in enumerate(a) if any(v)))
        c = next(j for j, x in enumerate(u) if x)
        a = [[(v[j]*u[c] - v[c]*u[j]) % p
              for j in range(len(u)) if j != c] for v in a]
        r += 1
    return r


def lin(x, a, b):
    return [(v + x[(i-a) % 7] + x[(i-b) % 7]) % 3 for i, v in enumerate(x)]


def inverse(a, b):
    table = {}
    for u in product(range(3), repeat=6):
        h = u + (-sum(u) % 3,)
        table[tuple(lin(h, a, b))] = h
    assert len(table) == 729
    return table


def set_up(plane):
    # 13 projective argument vectors. A homogeneous cubic is determined
    # by these values. Check this directly as well.
    pts = [p for p in product(range(3), repeat=3)
           if next((x for x in p if x), 0) == 1]
    assert len(pts) == 13
    for deg in (2, 3):
        rows = [[prod(t**v for t, v in zip(p, e)) for p in pts]
                for e in product(range(deg+1), repeat=3) if sum(e) == deg]
        assert dim(rows, 3) == len(rows)
    return [(p, [sum(a*b for a, b in zip(v, p)) % 3 for v in plane]) for p in pts]


def shift(x, j):
    return [x[(i+j) % 7] for i in range(7)]


def imag(x):
    return [sum(x[(i+j) % 7] - x[i-j] for j in (1, 2, 4)) % 3 for i in range(7)]


def test_planes():
    cases = [set_up(v) for v in PLANES]
    # I = r+r^2+r^4-r^3-r^5-r^6 satisfies I^2 = -7 = -1 mod 3.
    # All 28 norm-one elements are I^e r^j.
    start = [1, 0, 0, 0, 0, 0, 2]
    assert imag(imag(start)) == [-v % 3 for v in start]
    assert len({tuple(shift(x, j)) for j in range(7)
                for s in (1, -1) for x in ([s*v % 3 for v in start],
                                            [s*v % 3 for v in imag(start)])}) == 28
    for a, b in [(0, 1), (1, -1), (1, 3)]:
        table = inverse(a, b)
        remaining = []
        for e, j in product(range(4), range(7)):
            for pts in cases[:2]:
                values = []
                for p, x in pts:
                    z = shift(x, j)
                    for _ in range(e):
                        z = imag(z)
                    constraint = sum(t*t for t in x) % 3
                    h = table[tuple((constraint-t*t) % 3 for t in x)]
                    second = lin(h, -a, -b)
                    values.append([constraint]+[t*t+v for t, v in zip(z, second)])
                if dim(values, 3) == 6:
                    break
            else:
                remaining.append((e, j))
        assert remaining == ([(0, 0), (2, 0)] if b == -1 else [])
        print('quadratic evaluations', (a, b), remaining)
    table = inverse(1, -1)
    for skew in product(range(3), repeat=3):
        for pts in cases:
            rows = []
            for p, x in pts:
                constraint = sum(t*t for t in x) % 3
                h = table[tuple((constraint-t*t) % 3 for t in x)]
                d = [sum(q*(x[(i+j) % 7]-x[i-j])
                         for j, q in enumerate(skew, 1)) for i in range(7)]
                # t^3 coefficient of (1), subtracting the first family from
                # the second, with X_i=Z_i=(1+t)^x_i, D_i=1+d_i*t^3.
                diff = []
                for i in range(7):
                    j, k = (i+1) % 7, i-1
                    xp = x[i]
                    second = d[i] + d[j] + d[k] + xp*h[j] - xp*h[k]
                    first = xp*h[k] - xp*h[j]
                    diff.append(second-first)
                rows.append(diff + [constraint*t for t in p])
            if dim(rows, 3) == 10:
                break
        else:
            raise AssertionError(skew)
    print('cubic evaluations: all 27 excluded')


def rank_five():
    options = list(product(range(6), repeat=3))
    for w in [(1, 4, 1, 4, 4, 3, 5), (1, 5, 5, 5, 3, 6, 5)]:
        def matrix(x):
            return [[int(i == j) + int((i-j) % 7 == 6)
                     + x[j]*int((i-j) % 7 == 1) for j in range(7)] for i in range(7)]

        def determinant(m, p):
            if len(m) == 1:
                return m[0][0] % p
            return sum((-1)**j*t*determinant([v[:j]+v[j+1:] for v in m[1:]], p)
                       for j, t in enumerate(m[0]) if t) % p

        # Solve the periodicity constraint by testing all four last/first
        # digits in a fixed nonsingular 5x5 chart, three times.
        x = w
        assert prod(x) % 7 == 1 and dim(matrix(x), 7) == 5
        def minors(x, p):
            # Check that N has rank at most five using its Schur complement.
            # Columns 0..4, rows 6,0..3 form a unit triangular submatrix.
            m = matrix(x)
            for i in range(5):
                pivot = m[i-1]
                assert pivot[i] == 1
                for j in range(i, 6):
                    m[j] = [(u-m[j][i]*v) % p for u, v in zip(m[j], pivot)]
            return [m[j][i] for j in (4, 5) for i in (5, 6)]
        assert minors(x, 7) == [0]*4
        for m in [7, 49, 343]:
            def vary(d):
                return tuple((v + m*q) % (m*7)
                             for v, q in zip(x, (d[0], 0, 0, 0, *d[1:])))
            # The residual depends affinely on the four digits.
            base = [t//m for t in minors(x, m*7)]
            jac = []
            for j in range(4):
                u = vary([int(i == j) for i in range(4)])
                jac.append([t//m-b for t, b in zip(minors(u, m*7), base)])
            assert determinant(jac, 7)
            lifts = [vary(d) for d in product(range(7), repeat=4)
                     if all((v+sum(q*t for q, t in zip(col, d))) % 7 == 0
                            for v, col in zip(base, zip(*jac)))]
            assert len(lifts) == 1
            x = lifts[0]
            assert prod(x) % (m*7) == 1 and not any(minors(x, m*7))
        print('lift modulo 2401', x)
        def included(c):
            l = [0]+list(c)+[-1-v for v in reversed(c)]
            ratios = [prod(pow(t, u, 7) for t, u in zip(shift(w, i), l)) % 7
                      for i in range(7)]
            v = [prod(ratios[:i]) % 7 for i in range(7)]
            return dim([row+[t] for row, t in zip(matrix(w), v)], 7) == 5
        options = [c for c in options if included(c)]
        print('rank of augmented matrix leaves', options)
    assert not options


def axis():
    # Use another prime and a different seventh root. Removing any one
    # column leaves a matrix of full column rank.
    p = 113
    r = next(j for j in range(2, p) if pow(j, 7, p) == 1)
    for u in (7, 9, 10):
        h = (0, 1, u)
        def row(i):
            # For the second half of a row reverse the ordered differences.
            return [sum((-1)**((i//7)*(a//7+b//7))*pow(r, i*s*(a-b), p)
                        for b in h) for s in (1, -1) for a in h]
        m = [row(i) for i in range(14)]
        for sub in combinations(range(14), 8):
            if len({i % 7 for i in sub}) < 7:
                assert dim([m[i][:5] for i in sub], p) == 5
    print('first-order ranks modulo', p, 'verified')



def half_turns():
    # Verify the eight coefficients of (6) in (5). After multiplication
    # by the determinant the Laurent exponents lie between -3 and 3.
    # Seven distinct nonzero integer evaluations therefore suffice.
    from fractions import Fraction

    def times(a, b):
        return [[sum(u*v for u, v in zip(row, col)) for col in zip(*b)] for row in a]

    for value in range(1, 8):
        y = Fraction(value)
        det = 1+y+1/y
        adj = [[1+1/y, -1], [-1, 1+y]]
        matrices = [[[y, 0], [0, 1/y]], [[0, 1], [1, 0]]]
        for i, j in product(range(2), repeat=2):
            m, n = matrices[i], matrices[j]
            correction = times(times(m, adj), n)
            first = [det*m[0][k]*(i == j)-correction[0][k] for k in range(2)]
            assert first == [[[1, 1], [y, -1-y]],
                             [[y, -1-1/y], [-1-y, 2+y+1/y]]][i][j]
    print('half-turn coefficients over the rationals verified')


if __name__ == '__main__':
    test_planes()
    rank_five()
    axis()
    half_turns()
