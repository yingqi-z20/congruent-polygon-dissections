"""Exact univariate test when both signed displacements vanish at the limit."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_critical import boolean, root


# Complex numbers are written x + sqrt(-3)*y.
def mul(z, w):
    a, b = z
    c, d = w
    return a * c - 3 * b * d, a * d + b * c


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def project(path, k, h, n):
    D = 1 + 3 * h * h
    v = Q(1 - 3 * h * h, D), Q(-2 * h, D)
    u = mul(root(1), v)
    z = (Q(0), Q(0))
    i = 0
    for e in path:
        mode = 1 if e % 6 < 3 else -1
        turn = u[0], mode * u[1]
        t = mul(root(-2 * (e % 3)), (-1, mode * Q(1 + h, 1 - 3 * h)))
        if e < 6:
            z = add(mul(turn, z), t)
            i += mode
        else:
            z = mul((turn[0], -turn[1]), add(z, (-t[0], -t[1])))
            i -= mode
    z = add(mul(root(2 * k), z), (Q(D, 2), 0))
    b = mul(n, root(2 * k))
    for j in range(abs(i)):
        b = mul(b, (u[0], u[1] if i > 0 else -u[1]))
    return b[0] * z[0] + 3 * b[1] * z[1], (k + 2 * i) % 3


def read():
    for line in Path(__file__).with_name("cross.txt").read_text().splitlines():
        cols = line.split()
        x, y, p, n = map(int, cols[:4])
        assert x * x + 3 * y * y > 0 and p in (0, 1, 2) and len(cols) == 4 + 3 * n
        rows = {}
        for word, j, v in zip(cols[4::3], cols[5::3], cols[6::3]):
            path = () if word == "0" else tuple(int(c, 16) - 1 for c in word)
            key = path, int(j)
            assert key not in rows and 0 <= key[1] < 3 and v in ("0", "1")
            assert all(0 <= k < 12 for k in path)
            assert all((a - b) % 12 != 6 for a, b in zip(path, path[1:]))
            rows[key] = int(v)
        boolean(rows)
        yield x, y, p, rows


def interpolate(values):
    # Newton forward differences. The common denominator is already cleared.
    pol = [0] * len(values)
    basis = [1]
    for k in range(len(values)):
        factor = factorial(k)
        assert values[0] % factor == 0
        for j, u in enumerate(basis):
            pol[j] += u * (values[0] // factor)
        values = [b - a for a, b in zip(values, values[1:])]
        basis = [a - k * b for a, b in zip([0] + basis, basis + [0])]
    return tuple(pol)


def build(x, y, p, rows):
    N = x * x + 3 * y * y
    n = Q(x * x - 3 * y * y, N), Q(2 * x * y, N)
    kmax = max(len(path) for path, k in rows)
    deg = 2 * kmax + 3
    pol = {}
    for key in rows:
        values = []
        for h in range(deg + 1):
            z, phase = project(*key, h, n)
            w = z * (4 * N * (1 - 3 * h) * (1 + 3 * h * h) ** kmax)
            assert w.denominator == 1
            values.append(int(w))
        pol[key] = interpolate(values), int((phase + p) % 3 != 0)
    q = interpolate(
        [4 * N * (1 - 3 * h) * (1 + 3 * h * h) ** kmax for h in range(deg + 1)]
    )
    return pol, rows, q


def chart(deg, a, b, d):
    # Map h=(a+b*x)/(d*(1+x)) and multiply by (d*(1+x))**deg.
    C = [[0] * (deg + 1) for _ in range(deg + 1)]
    for j in range(deg + 1):
        for k in range(j + 1):
            u = comb(j, k) * a ** (j - k) * b**k * d ** (deg - j)
            for l in range(deg - j + 1):
                C[k + l][j] += u * comb(deg - j, l)
    return C


def valid(data, a, b, d):
    pol, rows, q = data
    M = chart(len(q) - 1, a, b, d)

    def lift(p):
        return [sum(x * y for x, y in zip(row, p)) for row in M]

    base = lift(q)
    assert min(base) > 0
    values = [{0: [], 1: []}, {0: [], 1: []}]
    for key, (poly, tag) in pol.items():
        values[rows[key]][tag].append(lift(poly))
    lower, upper = Q(-1), Q(2)
    for u, v in product((0, 1), repeat=2):
        if not values[1][u] or not values[0][v]:
            continue
        gaps = [
            min(pos) - max(neg)
            for pos, neg in zip(zip(*values[0][v]), zip(*values[1][u]))
        ]
        if v == u:
            if min(gaps) < 0 or gaps[-1] <= 0 or (a > 0 and gaps[0] <= 0):
                return None
        elif v > u:
            lower = max(lower, max(Q(-9 * w, 8 * z) for w, z in zip(gaps, base)))
        else:
            upper = min(upper, min(Q(9 * w, 8 * z) for w, z in zip(gaps, base)))
    if lower < upper:
        return lower, upper


def all_L(tests):
    end = Q(0)
    for a, b in sorted(t for t in tests if t is not None):
        if a >= end:
            break
        end = max(end, b)
    return end > 1


def verify(data, a=0, b=1, d=20, depth=0):
    if all_L(valid(rec, a, b, d) for rec in data):
        return 1, depth
    if depth >= 12:
        raise ValueError("uncovered", a, b, d)
    left = verify(data, 2 * a, a + b, 2 * d, depth + 1)
    right = verify(data, a + b, 2 * b, 2 * d, depth + 1)
    return left[0] + right[0], max(left[1], right[1])


def main():
    if not __debug__:
        raise ValueError("Assertions required")
    data = []
    for x, y, p, rows in read():
        rec = build(x, y, p, rows)
        data.append(rec)
        print(
            "direction",
            x,
            y,
            "phase",
            p,
            "observations",
            len(rows),
            "degree",
            len(rec[-1]) - 1,
        )
    n, d = verify(data)
    print("h in (0,1/20], L in [0,1], subintervals", n, "maximum depth", d)


if __name__ == "__main__":
    main()
