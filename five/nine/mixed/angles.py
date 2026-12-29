"""All exceptional primitive character orders of type 3+2.

The fingerprint is used only one way. Equal algebraic integers have equal
fingerprints. Every putative exception is checked over the integers again.
"""
from functools import lru_cache
from math import gcd
from collections import defaultdict


@lru_cache(None)
def cyclotomic(n):
    f = [-1] + [0] * (n - 1) + [1]
    for i in range(1, n):
        if n % i:
            continue
        p = cyclotomic(i)
        q = [0] * (len(f) - len(p) + 1)
        for j in range(len(q) - 1, -1, -1):
            q[j] = f[-1]
            for k, val in enumerate(p):
                f[j+k] -= q[j]*val
            assert f.pop() == 0
        assert not any(f)
        f = q
    return f


def fingerprints(n):
    p = cyclotomic(n)
    modulus = 1 << 80
    a = [pow(157, i, modulus) for i in range(len(p)-1)]
    for j in range(n-len(a)):
        a.append(-sum(t*v for t, v in zip(p, a[j:])) % modulus)
    return [(a[i]+a[-i]) % modulus for i in range(n)]


def exact(n, x, y, z):
    p = cyclotomic(n)
    f = [0] * n
    for j in (0, x, -x, y, -y, x-y, y-x):
        f[j % n] += 1
    for j in (z, -z):
        f[j % n] -= 1
    for j in range(n-len(p), -1, -1):
        t = f[-1]
        for k, v in enumerate(p):
            f[j+k] -= v*t
        f.pop()
    return not any(f)


def normal(n, x, y, z):
    if n % 6:
        return False
    for a, b, c in ((0, x, y), (0, y, x), (x, y, 0)):
        if (a-b) % n == n//2 and z and z % (n//3) == 0:
            return True
        if (a-b) % n and (a-b) % (n//3) == 0:
            if z in ((c-2*a+b+n//2) % n, (-c+2*a-b+n//2) % n):
                return True
    return False


def exceptions(n):
    f = fingerprints(n)
    lookup = defaultdict(list)
    for z in range(n//2+1):
        lookup[f[z]].append(z)
    for x in range(n):
        for y in range(x, n):
            key = (1+f[x]+f[y]+f[x-y]) % (1 << 80)
            for z in lookup.get(key, ()):
                if gcd(x, y, z, n) == 1 and not normal(n, x, y, z):
                    if exact(n, x, y, z):
                        yield x, y, z


def orbit(n, x, y, z):
    for k in range(1, n):
        if gcd(k, n) != 1:
            continue
        v = [0, x*k % n, y*k % n]
        for i in range(3):
            a, b = sorted((v[j]-v[i]) % n for j in range(3) if i != j)
            yield a, b, min(z*k % n, -z*k % n)


def main():
    orders = []
    for n in range(1, 841):
        if n // gcd(n, 210) > 4:
            continue
        t = set(exceptions(n))
        if not t:
            continue
        reps = sorted({min(orbit(n, *v)) for v in t})
        assert t == set().union(*(set(orbit(n, *v)) for v in reps))
        print(n, len(t), reps)
        orders.append(n)
    assert orders == [5, 20, 24, 28, 42, 60]


if __name__ == "__main__":
    main()
