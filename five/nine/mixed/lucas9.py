"""Independent finite-field checks for T5. No number-field package required.
Represent a polynomial X^n+... by a coefficient list in increasing order.
"""

from math import gcd


def pol(k):
    return [0] * k + [1]


def plus(f, g, s=1):
    a = f + [0] * (max(len(f), len(g)) - len(f))
    for j, u in enumerate(g):
        a[j] += s * u
    return a


def times(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for j, u in enumerate(f):
        if u:
            for k, v in enumerate(g):
                h[j + k] += u * v
    return h


def trim(f, p):
    a = [x % p for x in f]
    while a and not a[-1]:
        a.pop()
    return a


def pgcd(f, g, p):
    f, g = trim(f, p), trim(g, p)
    while g:
        u = pow(g[-1], -1, p)
        while len(f) >= len(g):
            f = trim(plus(f, [0] * (len(f) - len(g)) + g, -u * f[-1]), p)
        f, g = g, f
    return [v * pow(f[-1], -1, p) % p for v in f]


def check(m, p):
    assert m % 18 == 0 and p > 3 and all(p % j for j in range(2, p))
    h = m // 18
    n = 2 * h
    f = plus(pol(m), [-1])
    phi = sum(gcd(m, j) == 1 for j in range(m))
    # z is the value of u under a character trivial on mu_9.
    b = pgcd([1, 3, 1], plus(pol(h), [1]), p)
    assert len(b) > 1 and pgcd(b, [1, 0, 1], p) == [1]
    C = plus(plus([1], pol(n)), pol(m - n))
    seen = set()
    for q in range(1, m):
        if gcd(q, n) != 1 or q in seen:
            continue
        seen.update(
            s * j * q % m for s in [1, -1] for j in range(1, m, 9) if gcd(j, m) == 1
        )
        D = times(C, plus(C, plus(pol(q), pol(m - q))))
        d = len(pgcd(D, f, p)) - 1
        d5 = len(pgcd(D, f, 5)) - 1
        print(m, q, p, b, phi, d5, d, "Lucas" if 6 * d5 >= 5 * phi else "mod5")
        assert d < phi
    assert seen == {j for j in range(m) if gcd(j, n) == 1}


if __name__ == "__main__":
    extra = [
        m
        for m in range(369, 6930, 9)
        if sum(gcd(m, j) == 1 for j in range(m)) <= 2 * m // 9 + 18
    ]
    assert extra == [630, 1260, 1890, 2520]
    for m, p in [
        (90, 11),
        (126, 29),
        (180, 41),
        (252, 281),
        (270, 31),
        (360, 2161),
        (630, 11),
        (1260, 41),
        (1890, 11),
        (2520, 2161),
    ]:
        check(m, p)
