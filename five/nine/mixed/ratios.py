from math import gcd, lcm
from functools import lru_cache
from itertools import combinations
from flint import nmod_poly, fmpz_poly
from collections import Counter
import sys

P = 5


@lru_cache(None)
def units(m):
    return [i for i in range(m) if gcd(i, m) == 1]


def phi(n):
    return len(units(n))


@lru_cache(None)
def div(m):
    return [d for d in range(1, m + 1) if m % d == 0]


@lru_cache(None)
def root(d):
    f = fmpz_poly.cyclotomic(d)
    x = fmpz_poly([0, 1])
    return tuple(x**i % f for i in range(d))


def spec(m, a, b, c, g):
    out = {}
    for d in div(m):
        u0 = root(d)

        def u(i):
            return u0[i % d]

        def v(i):
            return u(i) + u(-i)

        if v(a) + v(b) + v(a - b) + (1 - v(c) if g else 3 + v(c) + v(a - c) + v(b - c)):
            continue
        zero = not (1 + u(a) + u(b) + (0 if g else u(c)))
        out[d] = 1 + zero
    return out


def d5(m, a, b, c, g):
    x = nmod_poly([0, 1], 5)

    def f(L):
        return sum((x ** (i % m) for i in L), x * 0)

    av = [0, a, b] + ([] if g else [c])
    bv = [0, c] if g else [0]
    A = f(av)
    At = f(-j for j in av)
    B = f(bv)
    Bt = f(-j for j in bv)
    D = A.gcd(At).gcd(B).gcd(Bt)
    return D.gcd(x**m - 1).degree() + ((A * At - B * Bt) // D).gcd(x**m - 1).degree()


def canon(m, a, b, c, g):
    A = (0, a, b) if g else (0, a, b, c)
    arr = [(a, b, c)]
    for i in range(len(A)):
        B = [(A[j] - A[i]) % m for j in range(len(A)) if j != i]
        if g:
            B.append(min(c, m - c))
        for k in units(m):
            D = [i * k % m for i in B]
            if g:
                D[-1] = min(D[-1], m - D[-1])
                D[:2] = sorted(D[:2])
            else:
                D.sort()
            arr.append(tuple(D))
    return min(arr)


def family(m, a, b, c, g):
    A = (0, a, b) if g else (0, a, b, c)
    out = []
    for j, k in combinations(range(len(A)), 2):
        x, y = A[j], A[k]
        u = A[j] - A[k]
        rest = [v for a1, v in enumerate(A) if a1 not in (j, k)]
        if g:
            v = rest[0]
            for t in (c, -c):
                r = m // gcd(m, u, t - v + x)
                if (
                    r % 6 == 0
                    and u * r // m % 6 in (2, 4)
                    and ((t - v + x) * r // m + u * r // m) % 6 == 3
                ):
                    out.append((r, "III"))
            r = m // gcd(m, u, c)
            if r % 6 == 0 and u * r // m % 6 == 3 and c * r // m % 6 in (2, 4):
                out.append((r, "IV"))
        else:
            for v in rest:
                r = m // gcd(m, u, x - v)
                if (
                    r % 3 == 0
                    and u * r // m % 3
                    and (x - v) * r // m % 3 == (-u * r // m) % 3
                ):
                    out.append((r, "I"))
            v = rest[0] - rest[1]
            r = m // gcd(m, u, v)
            if r % 6 == 0 and u * r // m % 6 == 3 and v * r // m % 6 in (2, 4):
                out.append((r, "II"))
    return sorted(set(out))


def run(inputfile):
    seen = set()
    done = set()
    for l in inputfile:
        if "done" in l:
            m = int(l.split()[0])
            assert m not in done
            done.add(m)
            continue
        m, a, b, c, g = map(int, l.split())
        assert m not in done
        a, b, c = canon(m, a, b, c, g)
        if (m, a, b, c, g) in seen:
            continue
        seen.add((m, a, b, c, g))
        N = spec(m, a, b, c, g)
        nf = sum(phi(e) * v for e, v in N.items())
        d = phi(lcm(m, 9)) // 6
        if nf < 4 * d:
            continue
        f = d5(m, a, b, c, g)
        if f < 5 * d:
            continue
        H = family(m, a, b, c, g)
        yield m, a, b, c, g, nf, f, d, N, H
    assert done == set(range(1, 361))


if __name__ == "__main__":
    ct = Counter()
    for m, a, b, c, g, n, f, d, S, F in run(sys.stdin):
        if 18 % m == 0:
            key = "div18"
        elif F and F[0][0] <= 6:
            key = str(F[0][0]) + F[0][1]
        else:
            print(m, (a, b, c), g, n, f, S, F)
            if m == 36:
                assert (a, b, c, g) in [(1, 4, 7, 0), (1, 6, 16, 1)]
                key = "extra36"
            else:
                assert F[0] == (9, "I") and g == 0 and n == 2 * m // 9
                assert all((j % 9 in (3, 6)) == (m // gcd(m, j) in S) for j in range(m))
                key = "9I"
        ct[m, key] += 1
    for k, v in sorted(ct.items()):
        print(k, v)
    print(
        "total",
        sum(ct.values()),
        dict(
            sorted(
                sum((Counter({k: v}) for (m, k), v in ct.items()), Counter()).items()
            )
        ),
    )
