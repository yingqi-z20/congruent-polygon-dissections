"""Small projected denominators of C/Delta. Requires python-flint."""

from flint import fmpq_poly as Q, fmpz_poly as Z
from functools import lru_cache
from math import gcd

# n, coefficients of A, coefficients of B^*, primitive factor a+b(Y+Y^-1)
TABLE = (
    (6, (4, 2), (1,), (19, 8)),
    (6, (1, 5), (1,), (5, 1)),
    (5, (3, 2), (2,), (3, 2)),
    (5, (4, 1), (1, 1), (5, 1)),
    (4, (2, 2), (3,), (-1, 4)),
    (4, (4,), (2, 1), (11, -2)),
    (4, (3, 1), (2, 1), (5, 1)),
    (4, (2, 0, 2), (1, 1, 1), (1, 3)),
)


def polynomials(A, B, a, b):
    A, B = list(A), list(B)
    x = Z([0, 1])
    f = Z([b, a, b])
    assert gcd(a, b) == 1 and 2 * b != a
    D = Z(A) * Z(A[::-1]) * x ** (len(B) - 1) - Z(B) * Z(B[::-1]) * x ** (len(A) - 1)
    assert D % f == 0
    Cset = set()
    for r in (B, B[::-1]):
        for i, p in enumerate(A):
            if not p:
                continue
            for j, q in enumerate(r):
                if not q:
                    continue
                C = Z(A) * x**j - Z(r) * x**i
                R = abs(int(C.resultant(f)))
                assert R
                for l in (2, 3, 5):
                    while R % l == 0:
                        R //= l
                assert R == 1
                Cset.add(tuple(map(int, C)))
    return Q(D), [Q(list(C)) for C in Cset]


@lru_cache(None)
def possibilities():
    out = {0: {}, 4: {}, 5: {}, 6: {}}
    for n, A, B, (a, b) in TABLE + ((0, (), (), (5, 1)),):
        D, Cs = polynomials(A, B, a, b) if n else (Q([1, 5, 1]), [Q([1])])
        for m in range(2, 105):
            if m % 3 == 0:
                continue
            M = Q([-1] + [0] * (m - 1) + [1])
            g, I, _ = D.xgcd(M)
            if g.degree() != 0:
                continue
            assert D * I % M == Q([1])
            for C in Cs:
                P = int((C * I % M).denom())
                assert P % 7 == 0
                if P < 27**2:
                    out[n].setdefault(m, set()).add(P)
    return out


if __name__ == "__main__":
    for n, record in possibilities().items():
        print(n, [(m, sorted(v)) for m, v in sorted(record.items())])
