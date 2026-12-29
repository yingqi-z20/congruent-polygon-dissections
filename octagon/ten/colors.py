"""Five-residue check in 模五限制.md. No computer algebra or outside data."""
from itertools import product


def correlate(left, right, sign=1):
    return [sum((i+sign*j-k) % 5 == 0 for i in left for j in right)
            for k in range(5)]


def allowed(x, r):
    p = [(v+i) % 5 for i, v in enumerate(x)]
    q = [(v-i) % 5 for i, v in enumerate(x)]
    a, b, c, d = p[:r], p[r:], q[:r], q[r:]
    if correlate(a, b, -1) != correlate(b, a, -1):
        return False
    t, u = correlate(a, c), correlate(b, d)
    return len(set(i-j for i, j in zip(t, u))) == 1


def evaluate(x, r):
    # Independent evaluation of all six minors at a primitive fifth
    # root. Store a polynomial in the basis 1,w,w^2,w^3.
    def mult(row, col):
        coeff = [0]*5
        for a in row:
            for b in col:
                coeff[(a+b) % 5] += 1
        return tuple(q-coeff[4] for q in coeff[:4])
    pos = [v+i for i, v in enumerate(x)]
    neg = [v-i for i, v in enumerate(x)]
    a, b = pos[:r], pos[r:]
    c, d = neg[:r], neg[r:]
    row = [(a, b), (d, c)]
    row += [([-i for i in u], [-i for i in v]) for u, v in row]
    return all(mult(a, d) == mult(b, c)
               for i, (a, b) in enumerate(row) for c, d in row[i+1:])


def verify():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    for r in (1, 2):
        results = []
        for tail in product(range(5), repeat=4):
            x = (0,) + tail
            ok = allowed(x, r)
            assert ok == evaluate(x, r)
            if ok:
                assert not any(x) or len(set(x)) == 5
                results.append(''.join(map(str, x)))
        assert len(results) == 5
        print('r =', r, 'checked', 5**4, 'kept', *results)


if __name__ == '__main__':
    verify()
