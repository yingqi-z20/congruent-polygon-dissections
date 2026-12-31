"""Cross-check torsion orbits by traces and Schur jets by exact symbolic arithmetic."""

from collections import defaultdict
from functools import reduce
from math import gcd
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[3]
RECORD = ROOT / "复核记录/素数边/变号单位根.txt"


def ramanujan(n):
    """Trace of the t-th power of a primitive n-th root, for every residue t."""
    sums = [0] * n
    for d in sp.divisors(n):
        scale = d * int(sp.mobius(n // d))
        for j in range(0, n, d):
            sums[j] += scale
    return sums


def candidates(n):
    c = ramanujan(n)
    # L(x) = sum_i 2^i Tr(zeta^i x) modulo 2^89-1.
    # Use 2^n Tr(zeta^n x) = 2^n Tr(x) when updating the first index.
    mod = 2**89 - 1
    scale = (pow(2, n, mod) - 1) % mod
    val = sum(x << i for i, x in enumerate(c)) % mod
    tr = []
    for x in c:
        tr.append(val)
        val = ((val + scale * x) * ((mod + 1) // 2)) % mod
    if val != tr[0]:
        raise ValueError("trace indexing")
    E = [(tr[i] + tr[-i]) % mod for i in range(n)]
    bins = defaultdict(list)
    for k, e in enumerate(E):
        bins[e].append(k)
    ok = [n // gcd(n, j) not in (2, 3) for j in range(n)]
    units = [s for s in range(1, n + 1) if gcd(n, s) == 1]
    result = set()
    for i in range(n):
        if not ok[i]:
            continue
        for j in range(i, n):
            if not ok[j] or not ok[j - i]:
                continue
            value = (tr[0] + E[i] + E[j] + E[j - i]) % mod
            for k in bins.get(value, ()):
                if gcd(i, j, k, n) != 1:
                    continue
                vec = [(0, 1)]
                for a in (i, j, j - i, k):
                    sign = 1 if len(vec) < 7 else -1
                    vec.extend(((a, sign), (-a, sign)))
                # Sum of squared moduli over all embeddings. Exact iff zero.
                if sum(x * y * c[(a - b) % n] for a, x in vec for b, y in vec):
                    continue
                result.add(
                    min(
                        (s * u % n, s * v % n, s * k % n)
                        for s in units
                        for u, v in ((i, j), (j, i))
                    )
                )
    return result


def equations(n, i, j, k):
    # For d normalized to one, the common shift in (M,N,L) cancels.
    # Work directly with the two Schur products to degree two:
    # D_+,D_- are D_h-D_1, h = exp(+-s).
    z, x, t, q = sp.symbols("z x t q")

    # q is the linear term of rho with constant coefficient -1.
    # Retain degree-two Taylor coefficients as triples.
    def add(*terms):
        return tuple(map(sum, zip(*terms)))

    def mul(a, b):
        return tuple(sum(a[h] * b[m - h] for h in range(m + 1)) for m in range(3))

    def neg(a):
        return tuple(-v for v in a)

    def exp(a, u):
        v = z ** (a % n)
        return (v, v * u, v * u**2 * sp.Rational(1, 2))

    def U(s, sign):
        return add(
            exp(sign * i, sign * s * t),
            exp(sign * j, sign * s * (t + 1)),
            neg(exp(sign * k, sign * s * (t + x))),
        )

    def D(s):
        a = add(U(s, 1), U(s, -1), exp(j - i, s), exp(i - j, -s))
        return (0, a[1], a[2])

    def block(a, s):
        return add(U(s, 1), mul((-1, a * q, 0), U(s, -1)))

    P = mul(add(U(0, 1), U(0, -1)), mul(D(1), D(-1)))
    for s in (-1, 1):
        P = add(P, neg(mul(mul(block(s, 0), block(-s, s)), D(-s))))
    if sp.expand(P[0]) != 0 or sp.expand(P[1]) != 0:
        raise ValueError("lower terms")
    expr = sp.expand(P[2])
    if expr.has(t, q):
        raise ValueError("common shift or unit expansion still present")
    f = sp.Poly(expr, z, domain=sp.ZZ[x])
    r = f.rem(sp.Poly(sp.cyclotomic_poly(n, z), z, domain=sp.ZZ[x]))
    return {sp.Poly(v, x, domain=sp.ZZ) for v in r.all_coeffs() if v != 0}


def main():
    ns = sorted({int(n) for j in range(1, 9) for n in sp.divisors(210 * j)})
    rows = [
        tuple(map(int, line.split())) for line in RECORD.read_text().splitlines()[2:-1]
    ]
    expect = sorted((n, *v) for n in ns for v in candidates(n))
    if [r[:4] for r in rows] != expect:
        raise ValueError("orbit list differs")
    print("orders", len(ns), "orbits", len(rows))
    for n, i, j, k, count, g in rows:
        pols = equations(n, i, j, k)
        if len(pols) != count:
            raise ValueError("equations", n, i, j, k)
        values = [int(a.LC()) for a in pols if a.degree() == 0]
        values += [
            int(a.resultant(b))
            for a in pols
            for b in pols
            if a != b and a.degree() and b.degree()
        ]
        if (
            abs(reduce(gcd, values, 0)) != g
            or not g
            or any(p >= 59 for p in sp.factorint(g))
        ):
            raise ValueError("obstruction", n, i, j, k, g)
        print(n, i, j, k, g, sp.factorint(g))


if __name__ == "__main__":
    main()
