"""Modular determinant witnesses for T4. Work in the power basis of
Z[zeta_m] and the m cyclically ordered rotations of the line equation."""

from math import gcd
from random import Random
from flint import fmpz_poly, nmod_mat, nmod_poly


def sums(m, p, seed):
    f = fmpz_poly.cyclotomic(m)
    z = fmpz_poly([0, 1])
    b = fmpz_poly([1])
    w = []
    rng = Random(51979 * m + p + seed)
    weights = [rng.randrange(1, p) for j in range(f.degree())]
    for i in range(m):
        v = 1
        for k, a in enumerate(b.coeffs()):
            v = v * pow(weights[k], int(a), p) % p
        w.append(v)
        b = (b * z) % f
    assert b == 1
    return [w[i] * w[-i] % p for i in range(m)]


def det(m, d, q, p, seed):
    f = sums(m, p, seed)
    M = nmod_mat(m, m, p)
    for i in range(m):
        for j in [i, (i + d) % m, (i - d) % m]:
            M[i, j] = M[i, j] + 9 * f[j]
        for j in [(i + q) % m, (i - q) % m]:
            M[i, j] = M[i, j] + 9
        for j in range(9):
            k = (i + j * d) % m
            s = 2 if j % 3 == 0 else -1
            M[i, k] = M[i, k] + s
            for h in [(k + q) % m, (k - q) % m]:
                M[i, h] = M[i, h] - s
    return int(M.det())


def null(m, d, q):
    x = nmod_poly([0, 1], 5)
    l = 1 + x**d + x ** (m - d)
    a = l + x**q + x ** (m - q)
    f = x**m - 1
    return a.gcd(f).degree(), (a * l).gcd(f).degree()


def run():
    for m, p in [(90, 11), (126, 29), (180, 41), (252, 281), (270, 31), (360, 2161)]:
        a, b = 2, 1
        for i in range(m // 18):
            a, b = b, a + b
        assert not a % p and all(p % k for k in range(2, p))
        e = fmpz_poly.cyclotomic(m).degree()
        n = m // 9
        # Normalize the subgroup coefficient to zeta^n, then use its stabilizer.
        seen = set()
        for q in range(1, m):
            if gcd(q, n) != 1 or q in seen:
                continue
            seen.update(
                (s * q * k) % m
                for s in (-1, 1)
                for k in range(1, m, 9)
                if gcd(m, k) == 1
            )
            d, D = null(m, n, q)
            assert d < 5 * e // 6
            if D < 5 * e // 6:
                continue
            assert D < e
            for seed in range(20):
                v = det(m, n, q, p, seed)
                if v:
                    break
            print(
                m, q, "phi", e, "mod5", d, D, "p", p, "seed", seed, "det", v, flush=True
            )
            assert v != 0


if __name__ == "__main__":
    run()
