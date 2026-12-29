"""Forced propagation of differences from the two periodic five-colour rules.
Integers only.  This checks both the formal lattice and the special stripes.
"""

from fractions import Fraction
from stripes import rules, basis, mul, trace, make_beta


def check(v):
    if not v:
        raise ArithmeticError("failed propagation test")


def moves(angle):
    weights, Z, A = rules(angle)
    full = [0] * 5
    for i in range(3):
        for h in Z[i]:
            full[h] |= 1 << (18 + i)
    steps = [basis(j) for j in range(9)]
    if angle == 110:
        steps.extend(tuple(-a for a in basis(j - 1)) for j in range(9))
    else:
        steps.extend(basis(j + 6) for j in range(9))
    delta = [sum(x * y for x, y in zip(v, weights)) % 5 for v in steps]
    for (i, h, b), j in A.items():
        k = j + 9 * b
        check(j % 3 == (i - 1 + 2 * b) % 3)
        full[(h + delta[k]) % 5] |= 1 << k
    empty = (0,) * 6
    opt = [[] for _ in range(105)]

    def clause(row):
        literals = [
            (x, h % 5 * 21 + k, int(((full[h % 5] >> k) & 1) == v))
            for x, h, k, v in row
        ]
        check(sum(a[2] for a in literals) == 1)
        for p, i, s in literals:
            choices = [
                (j, tuple(x - y for x, y in zip(q, p)))
                for q, j, t in literals
                if t != s
            ]
            check(choices)
            opt[i].append(choices)

    for h in range(5):
        for i in range(3):
            for j in range(i, 9, 3):
                clause([(empty, h, 18 + i, 0), (empty, h, j, 1), (empty, h, 9 + j, 1)])
            for j0 in ((i - 1) % 3, 9 + (i + 1) % 3):
                clause(
                    [(empty, h, 18 + i, 1)]
                    + [(steps[k], h + delta[k], k, 1) for k in range(j0, j0 + 9, 3)]
                )
    for h, row in enumerate(opt):
        check(len(row) == (2 if h % 21 < 18 else 5))
        for a in row:
            for i, v in a:
                check((h // 21 + sum(x * y for x, y in zip(v, weights))) % 5 == i // 21)
                check(
                    any(
                        v == tuple(x - y for x, y in zip(u, w))
                        for u in steps + [empty]
                        for w in steps + [empty]
                    )
                )
    return opt


def drift(opt, lower, depth):
    game = [[[(j, lower(v)) for j, v in a] for a in row] for row in opt]
    v = [0] * len(game)
    for _ in range(depth):
        v = [max(min(t + v[j] for j, t in a) for a in row) for row in game]
    return min(v)


def stripe_bounds(angle, n, weights=None):
    # bisection, then bound the six errors L(r^j t) - Tr(beta r^j)
    den = 1 << 384

    def cubic(x):
        return x**3 - 3 * x * den**2 + den**3

    lo = 3 * den // 2
    hi = 8 * den // 5
    check(cubic(lo) < 0 < cubic(hi))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if cubic(mid) > 0:
            hi = mid
        else:
            lo = mid
    # twice cosine, as a quadratic in 2*cos(40 deg.)
    C = [(2, 0, 0), (0, 1, 0)]
    for _ in range(4):
        x, y, z = C[-1]
        a, b, c = C[-2]
        C.append((-z - a, x + 3 * z - b, y - c))

    def bound(b):
        a, x, y = [sum(u * p[j] for p, u in zip(C, b)) for j in range(3)]
        a -= trace(b)

        def endpoint(i):
            return (a * den + x * (lo if (x >= 0) == i else hi)) * den + y * (
                lo if (y >= 0) == i else hi
            ) ** 2

        return endpoint(True), endpoint(False)

    beta = make_beta(n, rules(angle)[0] if weights is None else weights)
    values = [bound(mul(beta, basis(j))) for j in range(6)]

    def lower(v):
        return sum(a * b[int(a < 0)] for a, b in zip(v, values))

    return lower, den * den


if __name__ == "__main__":
    n = 60
    eps = 48 * Fraction(2, 3) ** n
    check(14410 * eps < 1)
    for angle, vec, d in [
        (110, (0, -1, 0, 1, 1, -1), 6),
        (240, (0, 0, 0, -1, -1, 1), 4),
    ]:
        opt = moves(angle)
        b = drift(opt, lambda v: sum(x * y for x, y in zip(v, vec)), d)
        check(b >= 1)
        print(angle, "lattice", d, "steps", "gain >=", b)
        lower, scale = stripe_bounds(angle, n)
        g = drift(opt, lower, 36)
        check(g >= eps * scale / 20)
        print(
            angle,
            "stripes",
            n,
            "36 steps",
            "gain/eps >=",
            Fraction(g * 10**6 // (eps * scale), 10**6),
        )
