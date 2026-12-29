"""Counting pairs of roots for 等和.md. Only integer arithmetic is needed."""
from collections import Counter
from itertools import product
from math import gcd


def number(t):
    return 60 // gcd(t, 60)


def pair(a, b):
    i, j = number(a), number(b)
    if i == j == 5:
        return (a+b) % 60 != 0 and (a-b) % 60 != 0
    return {i, j} in ({2, 6}, {3, 4})


def count(m, n):
    return Counter((a*n-b*m) % 60
                   for a, b in product(range(60), repeat=2) if pair(a, b))


def verify():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    ans = []
    for m in range(2, 6):
        for n in range(1, m):
            if gcd(m, n) != 1:
                continue
            c = count(m, n)
            assert sum(c.values()) == 20
            full = sorted(t for t in c if c[t] >= 2*m)
            print((m, n), 'at 1:', c[0], 'sufficient counts:', full)
            if c[0] >= 2*m:
                ans.append((m, n, full))
    assert ans == [(2, 1, [0, 10, 50]), (3, 1, [0]), (4, 3, [0])]


if __name__ == "__main__":
    verify()
