"""Type I elimination using the Fourier coefficients from bands.py."""

import sympy as S
from bands import groups, ctx
from minors import P, rows, specialize, common

a, A, b, B, c, d, r, t = ctx.gens()
zero = r * 0


def sub(mode):
    s = a * r * r - A + b * r
    v = (a - A + B) * r
    e = d if mode else zero
    return [
        4 * r * a,
        4 * r * A,
        4 * r * c + s + v + 2 * e * r,
        4 * r * c - s - v + 2 * e * r,
        4 * r * c - s + v,
        4 * r * c + s - v,
        r,
        t,
    ]


def small(F):
    H = F[-1]
    D = F[-2]
    off = F[0]
    assert off[0] == 3 * a * a * r * r
    # Raw variables x,X,y,Y,z,Z.
    C = (r + 1) * a - (b - B + c + d)
    Cb = (1 + r) * A - r * (B - b + d + c)
    assert D[1] == 3 * r**4 * (b + B - c - d) * (
        (A * A - (1 + r * r) * A * a) * C * r
        + (r * r * a * a - (1 + r * r) * a * A) * Cb
    )

    def strip(g):
        i = min(v[6] for v in g.to_dict())
        return g // (r**i)

    def small0(g):
        return strip(g.compose(*sub(1)).compose(zero, zero, b, B, c, d, r, t))

    assert small0(off[1]) == 8 * d * (b + B + 4 * c)
    assert small0(off[2]) == -8 * (b * B + 4 * c * d - 3 * d * d)
    assert small0(off[3]) == -8 * d * (b + B - 4 * c)
    assert small0(D[2]) == 64 * d * d * ((b + B) ** 2 + 48 * c * c)
    assert small0(H[1]) == 16 * d * (b + B + 4 * c) * ((b + B + 4 * c) ** 2 + 4 * d * d)
    # Extra D0=0 points.
    for i, j in [(0, 1), (1, -1)]:
        V = (a, -a * r ** (2 * i), -2 * a * r * i, -2 * a * (1 - i), c, zero, r, t)
        f = H[3].compose(*sub(0)).compose(*V)
        h = 4 * c * r - a * (r * r - 1) if not i else 4 * c + a * (r * r - 1)
        k = f // h
        assert k * h == f
        g = k.gcd(a**4 * r**20 * (r**4 - 1) ** 4)
        assert (k // g).is_constant() and k
    print("small factors and exceptional points checked")


def work(F, mode):
    D, H = F[-2:]
    g = []
    for L, ii in [(D, range(1, 6)), (H, (2, 3, 4, 5, 6) if mode else (2, 6))]:
        for k in ii:
            f = L[k].compose(*sub(mode))
            if not f:
                continue
            if mode:
                Q = 4 * r
                f = f.compose(
                    a * Q, A * Q, b * Q, -b * Q, (a * r + A) * (1 + r), d * Q, r, t
                )
            g.append(f)
    idx = (0, 1, 2, 5) if mode else (0, 1, 2, 3)
    if mode:
        subs = [
            (a, A, zero, zero, c, -a - A, r, t),
            (r * a, r * A, zero, zero, c, -a * r * r - A, r, t),
            (a, a, zero, zero, c, zero, r, t),
            (a, a * r * r, zero, zero, c, zero, r, t),
        ]
    else:
        subs = [(a, k * a, b, zero, c, d, r, t) for k in (1, -1)] + [
            (a, k * a * r * r, zero, B, c, d, r, t) for k in (1, -1)
        ]
        subs += [
            (a, -a, zero, -2 * a, c, d, r, t),
            (a, -a * r * r, -2 * a * r, zero, c, d, r, t),
        ]
    for f in g:
        for v in subs:
            assert not f.compose(*v)
    factors = common(rows(g, idx, 6), 69 if mode else 56, 3 if mode else 2)
    x = P([0, 1])
    rem = []
    for f, _ in factors:
        if (x * (x**12 - 1)) % f:
            assert not mode
            assert f.degree() in (8, 88)
            assert S.Poly(
                list(reversed(f.coeffs())), S.Symbol("q"), domain="ZZ"
            ).is_irreducible
            rem.append(f.degree())
            p = 1021
            q = next(q for q in [795, 1016] if f(q) % p == 0)
            N = specialize(rows(g, idx, 7), p, q)
            assert N.rank() == 88
            print(
                "exception",
                f.degree(),
                "prime",
                p,
                "root",
                q,
                "rank",
                N.rank(),
                flush=True,
            )
    assert sorted(rem) == ([] if mode else [8, 88])


if __name__ == "__main__":
    F = list(groups(1))
    small(F)
    for m in (0, 1):
        work(F, m)
