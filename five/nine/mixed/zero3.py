"""The exceptional H=0 branch of type III, using the determinant and step4."""

from functools import reduce
from itertools import combinations
import sympy as S
from flint import nmod_mpoly_ctx, nmod_mat
from bands import groups, ctx, f2s, Y, Z, q


def eliminate(eqns):
    A = S.Matrix([[f.expand().coeff(Z, j) for j in range(3)] for f in eqns])
    F = A.det().expand()
    R = [S.resultant(a, b, Z) for a, b in zip(eqns, eqns[1:] + eqns[:1])]
    return reduce(S.gcd, [S.resultant(F, h, Y) for h in R])


def checkrank(f, L, h):
    sf = S.Poly(f, q)
    assert sf.is_irreducible
    p, t = next(
        (int(p), a)
        for p in S.primerange(100, 3000)
        for a in range(2, p)
        if int(sf.eval(a)) % p == 0 and pow(a, 12, p) != 1
    )
    assert S.isprime(p) and int(sf.eval(t)) % p == 0
    R = nmod_mpoly_ctx.get(("a", "b"), p)

    def put(f):
        return R.from_dict(
            {(i, j): int(v) % p for (i, j), v in S.Poly(f.subs(q, t), Y, Z).terms()}
        )

    def det(a, b, c):
        return (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
        )

    H = [list(map(put, r)) for r in h]
    W = [(put(g), 2) for g in L] + [(det(*v), 6) for v in combinations(H, 3)]
    rows = []
    for g, m in W:
        for j in range(7 - m):
            for i in range(7 - m):
                r = [0] * 49
                for (k, l), v in g.to_dict().items():
                    assert k <= m and l <= m
                    r[7 * (j + k) + i + l] = int(v)
                rows.append(r)
    d = nmod_mat(rows, p).rank()
    assert d == 49
    print("degree, p, image, rows, rank", sf.degree(), p, t, len(rows), d)


def check(off, det, bridge):
    x, X, y, w, z, u, g, j = ctx.gens()

    def sub(h):
        return h.compose(z + w, u + y, y, w, z, u, g, j)

    assert sub(off[0]) == sub(off[3]) == 0
    assert sub(off[1]) == 2 * (w * u + w * z + 2 * u * g * y + g * y * z)
    assert sub(off[2]) == 2 * (w * u + 2 * w * z + u * g * y + g * y * z)
    L = []
    for h in det[2:5]:
        G = sub(h)
        for e in G.to_dict():
            assert e[2] + e[3] == e[4] + e[5] == 2
        L.append(f2s(G.compose(x, X, g**0, w, g**0, u, g, j)))
    H = []
    for v in bridge:
        if not v:
            continue
        row = [0] * 3
        for e, b in sub(v).to_dict().items():
            a, c = e[2] + e[3], e[4] + e[5]
            assert a + c == 4 and 1 <= a <= 3
            row[a - 1] += int(b) * Y ** e[3] * Z ** e[5] * q ** e[6]
        H.append(row)
    assert len(L) == 3 and len(H) == 6
    result = eliminate(L)
    assert result
    print("eliminant", S.factor(result))
    for f, _ in S.factor_list(result)[1]:
        if S.rem(q * (q**12 - 1), f, q) != 0:
            checkrank(f, L, H)


if __name__ == "__main__":
    A = list(groups(3))
    check(A[0], A[4], A[5])
