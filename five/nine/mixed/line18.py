"""The two pairings tests for the 18th roots. Only rational arithmetic."""
from fractions import Fraction as Q

one, t, tt = (1, 0, 0), (0, 1, 0), (0, 0, 1)


def add(a, b, k=1):
    return tuple(x + k * y for x, y in zip(a, b))


def mul(a, b):
    v = [0] * 5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    for i in (4, 3):  # t^3 = 3t + 1
        v[i - 2] += 3 * v[i]
        v[i - 3] += v[i]
    return tuple(v[:3])


def pairings(items):
    if not items:
        yield []
        return
    a, *tail = items
    for b in items:
        for rest in pairings([j for j in tail if j != b]):
            for k in ((1,) if a == b else (1, -1)):
                yield [(a, b, k)] + rest


def rows(y, z, w, matching):
    # Twice the four vectors centred at w/2, stored as coefficients of 1,t,t^2 in s,
    # and a constant. The last one is 4(s-1)-w.
    base = (one, t, tt)
    v = [[mul(add(h, h), a) for a in base] + [add((0, 0, 0), w, -1)]
         for h in (y, z, w, (2, 0, 0))]
    v[3][3] = add(v[3][3], one, -4)
    rel = add(y, z, -1)
    assert any(rel)
    for i, j, k in matching:
        a = [add(x, y, k) for x, y in zip(v[i], v[j])]
        for p, q in ((0, 1), (1, 2), (2, 0)):
            yield [Q(b[p] * rel[q] - b[q] * rel[p]) for b in a]


def solve(equations):
    basis = {}
    for row in equations:
        for j in sorted(basis):
            row = add(row, basis[j], -row[j])
        i = next((j for j, b in enumerate(row) if b), None)
        if i is None:
            continue
        if i == 3:
            return None
        a = tuple(x / row[i] for x in row)
        for j, b in list(basis.items()):
            basis[j] = add(b, a, -b[i])
        basis[i] = a
    assert len(basis) == 3
    r = tuple(-basis[i][3] for i in range(3))
    assert all(x.denominator == 1 for x in r)
    return tuple(map(int, r))


def main():
    a = t
    b = (2, 0, -1)
    c = (-2, -1, 1)
    common = None
    for y, z, w in ((a, b, c), (b, c, a), (c, a, b)):
        cases = list(pairings([0, 1, 2, 3]))
        ans = {solve(rows(y, z, w, p)) for p in cases} - {None}
        print('remaining exponent', w, 'pairings', len(cases), 'solutions', sorted(ans))
        common = ans if common is None else common & ans
    assert common == {one}
    print('intersection', sorted(common))


if __name__ == '__main__':
    main()
