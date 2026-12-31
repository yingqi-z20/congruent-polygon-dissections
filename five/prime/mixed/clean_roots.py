"""Exact torsion and Hessian tests for a variable prime, with no prime-side input."""

from functools import lru_cache, reduce
from itertools import combinations, permutations
from math import gcd, isqrt, prod


@lru_cache(None)
def cyclo(n):
    """Ascending coefficients of Phi_n by monic divisors of X^n - 1."""
    poly = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            poly = divide(poly, cyclo(d), True)
    return poly


def divide(poly, divisor, exact=False):
    if divisor[-1] != 1:
        raise ValueError("expected monic divisor")
    work = list(poly)
    d = len(divisor) - 1
    q = [0] * (len(work) - d)
    for i in range(len(work) - 1, d - 1, -1):
        c = work[i]
        q[i - d] = c
        if c:
            for j, b in enumerate(divisor):
                work[i - d + j] -= c * b
    if exact:
        if any(work):
            raise ValueError("inexact division")
        return q
    return work[:d]


def isprime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


def powers(n):
    # A necessary test only. Every retained triple is checked in characteristic 0.
    p = 10000 * n + 1
    while not isprime(p):
        p += n
    for y in range(1, p):
        x = pow(y, (p - 1) // n, p)
        if pow(x, n, p) != 1:
            continue
        a = [pow(x, j, p) for j in range(n)]
        if len(set(a)) == n:
            if sum(c * pow(x, j, p) for j, c in enumerate(cyclo(n))) % p:
                raise ValueError("wrong root")
            return p, [(a[i] + a[-i]) % p for i in range(n)]
    raise ValueError("primitive root missing")


def common_zero(n, i, j, k):
    a = [0] * n
    a[0] = 1
    for h, sign in ((i, 1), (j, 1), (j - i, 1), (k, -1)):
        a[h % n] += sign
        a[-h % n] += sign
    return not any(divide(a, cyclo(n)))


def representative(n, i, j, k):
    return min(
        (s * a % n, s * b % n, s * k % n)
        for s in range(1, n + 1)
        if gcd(s, n) == 1
        for a, b in ((i, j), (j, i))
    )


def triples(n):
    p, values = powers(n)
    inverse = {}
    for k, value in enumerate(values):
        inverse.setdefault(value, []).append(k)
    good = {j for j in range(n) if n // gcd(n, j) not in (2, 3)}
    roots = set()
    # A unit times the first exponent can be chosen equal to gcd(i,n) mod n.
    for i in sorted(good):
        if i != gcd(i, n) % n:
            continue
        for j in sorted(good):
            if (j - i) % n not in good:
                continue
            h = (1 + values[i] + values[j] + values[(j - i) % n]) % p
            for k in inverse.get(h, ()):
                if gcd(n, i, j, k) == 1 and common_zero(n, i, j, k):
                    roots.add(representative(n, i, j, k))
    return sorted(roots)


def hessian(n, i, j, k):
    # A term is (coefficient, exponent of zeta, exponent of the unknown A/d).
    def pair(b, s=1, m=1, a=0):
        return [(m, b, a), (s * m, -b, a)]

    S = pair(i) + pair(j) + pair(k, m=-1)
    V = pair(i, -1) + pair(j, -1) + pair(k, -1, -1)
    D1 = pair(j - i, -1) + pair(j, -1) + pair(k, -1, -1, 1)
    D2 = pair(j - i) + pair(j) + pair(k, 1, -1, 2)
    V1 = pair(j) + pair(k, 1, -1, 1)
    out = [[0] * n for _ in range(3)]
    for scale, a, b, c in ((-1, S, D1, D1), (-1, V, V, D2), (2, V, V1, D1)):
        for x, u, r in a:
            for y, v, s in b:
                for z, w, t in c:
                    out[r + s + t][(u + v + w) % n] += scale * x * y * z
    cols = [divide(poly, cyclo(n)) for poly in out]
    return sorted({row for row in zip(*cols) if any(row)})


def resultant(a, b):
    d, e = (2 if r[2] else 1 if r[1] else 0 for r in (a, b))
    if d == 0 or e == 0:
        # A nonzero constant alone obstructs a common root.
        return a[0] if d == 0 else b[0]
    rows = []
    for f, deg, num in ((a, d, e), (b, e, d)):
        for t in range(num):
            rows.append(t * [0] + list(f[: deg + 1]) + [0] * (num - 1 - t))
    ans = 0
    for perm in permutations(range(d + e)):
        inv = sum(x > y for x, y in combinations(perm, 2))
        ans += (-1) ** inv * prod(r[c] for r, c in zip(rows, perm))
    return ans


def obstruction(rows):
    values = [r[0] for r in rows if not (r[1] or r[2])]
    values.extend(resultant(a, b) for a, b in combinations(rows, 2))
    g = abs(reduce(gcd, values, 0))
    if not g:
        raise ValueError("no obstruction", rows)
    q = g
    for prime in (2, 3, 5, 7, 19):
        while q % prime == 0:
            q //= prime
    if q != 1:
        raise ValueError("unhandled prime", g)
    return g


def main():
    orders = [n for n in range(1, 8 * 210 + 1) if n // gcd(n, 210) <= 8]
    print("orders", len(orders), "through", max(orders))
    count = 0
    print("order i j k nonzero_rows obstruction_gcd")
    for n in orders:
        for i, j, k in triples(n):
            rows = hessian(n, i, j, k)
            print(n, i, j, k, len(rows), obstruction(rows))
            count += 1
    print("orbits", count)


if __name__ == "__main__":
    main()
