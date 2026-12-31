"""Integer identities for 角差直线.md. Python standard library only."""

from collections import Counter, defaultdict
from itertools import product
from math import gcd


def require(ok):
    if not ok:
        raise ArithmeticError("a polynomial identity failed")


# Laurent polynomials in u,v,w, ordinary polynomials in a,l,k.
class Poly(dict):
    def __add__(self, other):
        result = Poly(self)
        for mon, c in other.items():
            result[mon] = result.get(mon, 0) + c
            if not result[mon]:
                del result[mon]
        return result

    def __neg__(self):
        return Poly({m: -v for m, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({m: other * v for m, v in self.items() if other})
        table = defaultdict(int)
        for p, f in self.items():
            for q, g in other.items():
                table[tuple(a + b for a, b in zip(p, q))] += f * g
        return Poly({m: v for m, v in table.items() if v})

    def star(self):
        # Inversion of torus coordinates, leaving parameters unchanged.
        return Poly({(-i, -j, -k, *r): c for (i, j, k, *r), c in self.items()})

    def logdiff(self, i):
        return Poly({m: v * m[i] for m, v in self.items() if m[i]})


one = Poly({(0,) * 6: 1})
u, v, w, a, ell, kk = [
    Poly({tuple(int(j == i) for j in range(6)): 1}) for i in range(6)
]
M = ell - a
N = M + one
U = u + v - w
C = one + v * u.star() + u * v.star()
S = U + U.star()
D = C + S
D_u, D_v, D_w = (D.logdiff(b) for b in range(3))


def rate(poly):
    return poly.logdiff(0) * M + poly.logdiff(1) * N + poly.logdiff(2) * ell


def hessian(sign):
    p = U + U.star() * sign
    return p * rate(p) * rate(D) * 2 - S * rate(D) * rate(D) - p * p * rate(rate(D))


def tangent(poly, i, j):
    return (
        poly.logdiff(0) * (D_w * j - D_v * kk)
        + poly.logdiff(1) * (D_u * kk - D_w * i)
        + poly.logdiff(2) * (D_v * i - D_u * j)
    )


def equations(poly, i, j, b):
    # w^2+w+1=0. The free coordinate z satisfies z^d=(-1)^f w^(-b).
    table = defaultdict(lambda: defaultdict(int))
    for kind, d, f in ((0, i + j, j), (1, j, i), (2, i, j)):
        if not d:
            continue
        for (x, y, z, *params), c in poly.items():
            degree, parity = ((x + y, y), (y, x), (x, y))[kind]
            quotient, rest = divmod(degree, abs(d))
            if d < 0:
                quotient = -quotient
            if (parity + f * quotient) % 2:
                c = -c
            power = (z - b * quotient) % 3
            for k in (0, 1) if power == 2 else (power,):
                table[kind, rest, k][tuple(params)] += -c if power == 2 else c
    for row in table.values():
        reduced = {m: c for m, c in row.items() if c}
        if reduced:
            yield reduced


def bezout(x, y):
    r, s, t = abs(x), 1, 0
    q, g, h = abs(y), 0, 1
    while q:
        quot, rem = divmod(r, q)
        r, s, t, q, g, h = q, g, h, rem, s - quot * g, t - quot * h
    return r, s if x > 0 else -s, t if y > 0 else -t


def monomials(n, use_k):
    for i in range(n + 1):
        for j in range(n - i + 1):
            for k in range(n - i - j + 1 if use_k else 1):
                yield i, j, k


def integer_multiple(rows, target, degree):
    use_k = any(m[2] for f in rows for m in f)
    if not use_k and any(m[2] for m in target):
        return 0
    mons = sorted(monomials(degree, use_k), key=lambda m: (sum(m), m), reverse=True)
    position = {m: j for j, m in enumerate(mons)}
    pivots = {}
    for row in rows:
        for r, s, t in monomials(degree - max(map(sum, row)), use_k):
            z = [0] * len(mons)
            for (i, j, k), value in row.items():
                z[position[i + r, j + s, k + t]] = value
            for index, x in enumerate(z):
                # Update the current row after every elimination.
                x = z[index]
                if not x:
                    continue
                if index not in pivots:
                    pivots[index] = z
                    break
                old = pivots[index]
                y = old[index]
                if x % y == 0:
                    quotient = x // y
                    z = [b - quotient * a for a, b in zip(old, z)]
                else:
                    g, alpha, beta = bezout(y, x)
                    pivots[index] = [alpha * a + beta * b for a, b in zip(old, z)]
                    z = [-(x // g) * a + (y // g) * b for a, b in zip(old, z)]
                require(z[index] == 0)
    z = [target.get(m, 0) for m in mons]
    scale = 1
    for index in range(len(z)):
        x = z[index]
        if not x:
            continue
        if index not in pivots:
            return 0
        row = pivots[index]
        y = row[index]
        g = gcd(x, y)
        scale *= y // g
        z = [(y // g) * b - (x // g) * a for a, b in zip(row, z)]
    require(not any(z))
    return abs(scale)


def target_for(i, j, b, sign):
    # The first two exceptional patterns force k=0 in F_p because a+1 is nonzero.
    if sign == 1 and (i, j, b) == (1, -1, 1):
        return {(1, 0, 1): 1, (0, 0, 1): 1}
    if sign == 1 and (i, j) == (1, 0) and b:
        return {(0, 0, 1): 1}
    return {(0, 0, 0): 1}


def certify(i, j, b, sign, h):
    target = target_for(i, j, b, sign)
    rows = list(equations(h, i, j, b))
    for steps, degrees in ((0, range(2, 5)), (2, range(3, 7))):
        if steps:
            f = tangent(h, i, j)
            for poly in (f, tangent(f, i, j)):
                rows.extend(equations(poly, i, j, b))
        for d in degrees:
            val = integer_multiple(rows, target, d)
            if not val:
                continue
            r = val
            for p in (2, 3, 5, 7):
                while r % p == 0:
                    r //= p
            if r == 1:
                return steps, d, val
    raise ArithmeticError((i, j, b, sign))


def main():
    by_sign = {e: hessian(e) for e in (-1, 1)}
    total = Counter()
    forced = []
    for i, j, b, sign in product(range(1, 9), range(-8, 9), range(3), (-1, 1)):
        if abs(j) > i or abs(i + j) > 4:
            continue
        if b == 0 and i % 3 == 0 and j % 3 == 0:
            continue
        if j == -i and b == 2:
            continue
        steps, d, val = certify(i, j, b, sign, by_sign[sign])
        total[steps, d] += 1
        if (0, 0, 0) not in target_for(i, j, b, sign):
            forced.append((i, j, b, sign))
        print(i, j, b, sign, steps, d, val)
    require(sum(total.values()) == 204 and len(forced) == 3)
    print("checks", sum(total.values()), "jet/degree", sorted(total.items()))
    print("force k=0 mod p", forced)


if __name__ == "__main__":
    main()
