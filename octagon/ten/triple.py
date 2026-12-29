"""小角度表与二元导数的整数验证。见 三同向.md。"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, lcm

M = 420


@lru_cache(None)
def divisors(n):
    return tuple(i for i in range(1, n+1) if n % i == 0)


@lru_cache(None)
def trace(n, h):
    # Sum over all n-th roots minus sums over all smaller exact orders.
    return n * (h == n) - sum(trace(d, gcd(h, d)) for d in divisors(n) if d < n)


def inner(n, u, v):
    return sum(a*b*trace(n, gcd(n, i-j)) for i, a in u for j, b in v)


def diff(i, j):
    return [(i, 1), (-i, -1), (i+j, 1), (-i-j, -1)]


def torsion():
    # First root fixed at exp(2 pi i / d) by conjugation.
    pairs = set()
    orders = Counter()
    for d, e in product(range(1, 51), repeat=2):
        n = lcm(d, e)
        i = n // d
        for k in range(1, e+1):
            if gcd(k, e) != 1:
                continue
            j = k*n // e
            if n // gcd(n, i+j) > 50:
                continue
            terms = [0, i, -i, j, -j, i+j, -i-j]
            if sum(trace(n, gcd(n, a-b)) for a in terms for b in terms):
                continue
            # The logarithmic derivatives are independent over Q.
            u, v = diff(i, j), diff(j, i)
            assert inner(n, u, u)*inner(n, v, v) > inner(n, u, v)**2
            assert M % n == 0
            for h in range(1, n):
                if gcd(h, n) == 1:
                    pairs.add((i*h*M//n % M, j*h*M//n % M))
    for i, j in pairs:
        orders[M//gcd(M, i, j)] += 1
    print("Joint orders and ordered pairs", dict(sorted(orders.items())))
    assert orders == {7: 12, 12: 12, 30: 24}
    return pairs


def check():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    pairs = torsion()
    answer = {}
    for m in range(25):
        for n in range(max(m, 1), 25-m):
            if gcd(m, n) > 1:
                continue
            counts = Counter((x*n-y*m) % M for x, y in pairs)
            good = {i for i, c in counts.items() if c >= 2*(m+n)}
            if m == 0:
                good.add(M//2)  # A=-1 gives the nonzero constant -1.
            allowed = []
            for e in range(1, len(good)+1):
                if M % e:
                    continue
                for r in range(4):
                    if gcd(e, 4, r) != 1:
                        continue
                    target = (M//4)*r
                    values = {i for i in range(M) if e*i % M == target}
                    if len(values) == e and values <= good:
                        allowed.append((e, r))
            if allowed:
                print((m, n), "candidates (e, k mod 4)", allowed)
                answer[m, n] = allowed
    assert answer == {(0, 1): [(1, 2)], (1, 1): [(1, 1), (1, 2), (1, 3)],
                      (1, 2): [(1, 0)], (1, 3): [(1, 2)], (1, 4): [(1, 0)]}


if __name__ == "__main__":
    check()
