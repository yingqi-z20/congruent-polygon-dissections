"""Check the phase projections in 十四阶.md. Python 3.10+, no packages."""
from itertools import product

from angles14 import catalog, opposite_count, parity_difference

if not __debug__:
    raise RuntimeError('Enable assertions')

P = 29
W = [pow(7, i, P) for i in range(7)]
assert len(set(W)) == 7 and pow(7, 7, P) == 1


def rank(matrix):
    m = [[x % P for x in row] for row in matrix]
    d = 0
    for j in range(4):
        pivot = next((i for i in range(d, 4) if m[i][j]), None)
        if pivot is None:
            continue
        m[d], m[pivot] = m[pivot], m[d]
        for i in range(d+1, 4):
            if m[i][j]:
                m[i] = [(x*m[d][j]-y*m[i][j]) % P for x, y in zip(m[i], m[d])]
        d += 1
    return d


def allowed(terms, sign, v, scale):
    nullity = 0
    for k in range(7):
        m = [[0] * 4 for _ in range(4)]
        for (angle, neg, flip), digit in zip(terms, v):
            for h in (0, 1):
                for c in (0, 1):
                    i = h + 2*c
                    j = (h ^ neg) + 2*(c ^ flip)
                    entry = ((-1)**h * sign**c * scale * digit
                             + (-1)**c * k * angle)
                    m[i][j] += W[entry % 7]
        nullity += 4-rank(m)
    return nullity >= 4


def projective(zero):
    for z in product(range(7), repeat=4):
        if next((d for d in z if d), 0) != 1:
            continue
        v = iter(z)
        yield tuple(0 if j in zero else next(v) for j in range(6))


def check(x, y):
    terms = [(j % 7, j//7, c) for c, group in enumerate((x, y)) for j in group]
    # Two same-orientation placements of opposite sign have zero translation.
    zero = next((i, j) for i in range(6) for j in range(i+1, 6)
                if terms[i][2] == terms[j][2] and terms[i][1] != terms[j][1])
    points = list(projective(zero))
    assert len(points) == 400
    return tuple(sum(all(allowed(terms, sign, v, scale) for scale in (1, 2, 3))
                     for v in points) for sign in (1, -1))


def run():
    for n in (5, 4, 3):
        tests = []
        for x, y in catalog(n):
            counts = check(x, y)
            assert max(counts) < 57
            exceptional = (x, y) == ((0, 1, 3, 13), (0, 0))
            assert exceptional == (counts == (0, 0))
            if not exceptional:
                if n > 3:
                    assert opposite_count(x) >= n-3
                elif not (opposite_count(x) and opposite_count(y)):
                    assert parity_difference(x, 0) == parity_difference(y, 0)
            tests.append(counts)
            print(x, y, '=>', counts)
        assert len(tests) == {5: 5, 4: 11, 3: 15}[n]
        print(n, 'direct:', len(tests), 'patterns, maximum', max(map(max, tests)))


if __name__ == '__main__':
    run()
