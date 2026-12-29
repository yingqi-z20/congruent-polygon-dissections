"""Screen possible smallest actual subgroups h >= 12 for m > 360.
All orientation checks are upper bounds. Empty output of 'survives'
excludes a case without canonicalizing any of the placements.
"""

from math import gcd, lcm, isqrt
from functools import lru_cache
from collections import Counter
from ratios import family


@lru_cache(None)
def phi(n):
    a = n
    k = 2
    while k * k <= n:
        if n % k == 0:
            a -= a // k
            while n % k == 0:
                n //= k
        k += 1
    if n > 1:
        a -= a // n
    return a


@lru_cache(None)
def div(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def prime(p):
    return p > 1 and all(p % k for k in range(2, 1 + isqrt(p)))


@lru_cache(None)
def roots(m):
    p = 1 + (100000000 // m) * m
    while not prime(p):
        p += m
    g = next(
        t
        for t in (pow(a, (p - 1) // m, p) for a in range(2, p))
        if pow(t, m, p) == 1 and all(pow(t, d, p) != 1 for d in div(m) if d != m)
    )
    w = [pow(g, j, p) for j in range(m)]
    c = [x + w[-i] for i, x in enumerate(w)]
    L = []
    rem = m
    for d in sorted(div(m), key=phi, reverse=True):
        e = phi(d)
        rem -= e
        L.append(
            (
                e,
                rem,
                [w[j * (m // d) % m] for j in range(m)],
                [c[j * (m // d) % m] for j in range(m)],
            )
        )
    assert rem == 0
    return p, L


def passes(m, i, j, k, f, limit):
    p, L = roots(m)
    score = 0
    for e, rem, w, c in L:
        val = (
            c[i] + c[j] + c[i - j] + (1 - c[k] if f else 3 + c[k] + c[k - i] + c[k - j])
        )
        if val % p == 0:
            a = 1 + w[i] + w[j] + (0 if f else w[k])
            score += e * (1 + (a % p == 0))
        if score + 2 * rem < limit:
            return False
    return True


def records(m, h, f):
    n = m // h
    assert m == h * n
    if h % 6 == 0:
        if f:
            masks = [(3, 6, 2, 1), (3, 6, 4, 5), (4, 6, 3, 2), (4, 6, 3, 4)]
        else:
            masks = [(2, 6, 2, 3), (2, 6, 4, 3)]
    else:
        masks = []
    if not f:
        masks += [(1, 3, 1, 2), (1, 3, 2, 1)]
    for mode, b, x, y in masks:
        for i in range(x, h, b):
            for j in range(y, h, b):
                if gcd(i, j, h) != 1:
                    continue
                X, Y = n * i, n * j
                for U in div(h):
                    if gcd(U, n) != 1:
                        continue
                    U %= m
                    if mode == 1:
                        yield X, Y, U
                    if mode == 2:
                        yield X, U, (Y + U) % m
                    if mode == 3:
                        yield X, U, (Y + U) % m
                    if mode == 4:
                        yield X, U, Y


def bands(limit):
    stats = Counter()
    counts = Counter()
    for m in range(361, limit):
        b = phi(lcm(9, m)) // 6
        assert 6 * b == phi(lcm(9, m))
        if 4 * b > m + 2:
            continue
        for f in (0, 1):
            D, E = (62, 18) if f else (4, 20)
            assert 4 * b > D
            for h in range(12, min(m, E * m // (4 * b - D)) + 1, 6 if f else 3):
                if m % h or 4 * b > 2 * m // h + 2 * h - 2:
                    continue
                if h == 12 and 5 * b > 2 * m // h + 2 * h - 2:
                    continue
                c = 0
                for i, j, k in records(m, h, f):
                    c += 1
                    if passes(m, i, j, k, f, 4 * b):
                        H = family(m, i, j, k, f)
                        assert H and H[0][0] <= h
                        if H[0][0] < h:
                            counts["smaller"] += 1
                            continue
                        counts["survives"] += 1
                        if counts["survives"] < 30:
                            print("survives", m, h, i, j, k, f)
                if c:
                    stats[f, m, h] = c
                    counts[f] += c
    for f in (0, 1):
        pairs = [(m, h) for z, m, h in stats if z == f]
        print(
            "group",
            f,
            "pairs",
            len(pairs),
            "orders",
            len(set(m for m, h in pairs)),
            "largest",
            max(pairs),
        )
    print(limit, dict(counts))
    assert counts["survives"] == 0


if __name__ == "__main__":
    bands(90090)
