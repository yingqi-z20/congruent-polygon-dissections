"""计算各循环商上的位置表。仅用整数算术排除向量。"""

from orders import *
import itertools, collections, json, time, sys, os
from flint import fmpz_poly

K = {3: 15, 4: 13, 5: 9}


@lru_cache(None)
def validq(s, n):
    return [q for q in candidates(s) if q % (2 * n) == 0]


@lru_cache(None)
def maxrad(s, n):
    Q = validq(s, n)
    assert Q
    q = max(Q, key=lambda q: q / (phi[q] - 2))
    assert all(q * (phi[r] - 2) >= r * (phi[q] - 2) for r in Q)
    a = delimit(K[s], q)
    assert a <= 65536
    return a


@lru_cache(None)
def primes(b):
    return [i for i in range(2, b + 1) if phi[i] == i - 1]


@lru_cache(None)
def primorial(a, b):
    return math.prod(p for p in primes(b) if p > a)


def radical(v, bound, skip):
    if v == 0:
        return bound + 1
    for p in skip:
        while v % p == 0:
            v //= p
    r = 1
    lo = 1
    for hi in (31, 127, 511, 2047, 8191, 32767, 65536):
        if v == 1:
            return r
        if r * (lo + 1) > bound:
            return bound + 1
        if v < (lo + 1) ** 2:
            return r * v
        p = math.gcd(v, primorial(lo, hi))
        r *= p
        if r > bound:
            return r
        while p > 1:
            v //= p
            p = math.gcd(p, v)
        lo = hi
    return r if v == 1 else bound + 1


@lru_cache(None)
def cyc(n):
    return fmpz_poly([-1] + [0] * (n - 1) + [1])


def norm(x, n):
    a = [0] * n
    a[0] = 7 - len(x)
    for t in x:
        a[t % n] += 1
    return abs(int(fmpz_poly(a).resultant(cyc(n))))


def sig(x, n, bound, t0=None):
    y = norm(x, 2 * n)
    r = radical(y, bound, (3, 7))
    if r > bound:
        return None
    if t0 is None:
        t0 = norm(x, n)
    assert y and t0 and y % t0 == 0
    o = radical(y // t0, 65536, (2, 3))
    assert o > 65536 or 7 * r % o == 0
    return r, o


@lru_cache(None)
def integer_log(s, r):
    k = K[s]
    a = math.floor(100 * math.log(r, k))
    b = r**100
    while a and k**a > b:
        a -= 1
    while k ** (a + 1) <= b:
        a += 1
    assert k**a <= b < k ** (a + 1)
    return a


@lru_cache(None)
def budget(s, q, r, o):
    a = integer_log(s, 7 * r)
    b = integer_log(s, o)
    if a * (phi[q] - 2) + b * phi[q] > 150 * q:
        return False
    if (a + 1) * (phi[q] - 2) + (b + 1) * phi[q] <= 150 * q:
        return True
    return (7 * r) ** (phi[q] - 2) * o ** phi[q] <= K[s] ** (3 * q // 2)


def passes(s, q, n, sg):
    r, o = sg
    return budget(s, q, r, o if q // (2 * n) % 2 else 1)


def canonical(x, q):
    return min(tuple(sorted(a * j % q for j in x)) for a in units(q))


def divisors_check(x, q):
    return all(len({0} | {i % n for i in x}) >= 3 for n in divs(q) if n >= 13)


@lru_cache(None)
def distributions(s, g):
    # 偶位置和奇位置分别指定其模 n 标号。所有非零标号均须出现。
    D = range(g + 1)
    L = 7 - (3 if s == 5 else 2)
    ans = []
    for odds in [2] if s == 5 else [2, 5]:
        for E in itertools.combinations_with_replacement(D, L - odds):
            for O in itertools.combinations_with_replacement(D, odds):
                if len(set(E + O) | {0}) == g + 1:
                    ans.append((E, O))
    return ans


def prime_candidates(n, s, bound):
    assert n >= 5 and phi[n] == n - 1
    for g in range(1, s):
        if n >= 13 and g < 2:
            continue
        for tail in itertools.combinations(range(2, n), g - 1):
            Y = (1,) + tail
            A = [
                tuple(sorted(a * y % n for y in Y)) for a in (pow(z, -1, n) for z in Y)
            ]
            if min(A) != Y:
                continue
            Y = (0,) + Y
            E = [y if not y % 2 else y + n for y in Y]
            O = [y if y % 2 else y + n for y in Y]
            cache = {}
            for U, V in distributions(s, g):
                key = tuple(sorted(U + V))
                if key not in cache:
                    v = norm(tuple(Y[i] for i in key), n)
                    cache[key] = v if radical(v, bound, (3, 7)) <= bound else None
                t0 = cache[key]
                if not t0:
                    continue
                x = tuple(sorted([E[i] for i in U] + [O[i] for i in V]))
                if divisors_check(x, 2 * n):
                    yield x, t0


def lift(n, s, m, base):
    assert n % m == 0
    for z in base:
        groups = collections.Counter(z)
        blocks = [
            list(itertools.combinations_with_replacement(range(x, 2 * n, 2 * m), c))
            for x, c in groups.items()
        ]
        for L in itertools.product(*blocks):
            x = sum(L, ())
            if math.gcd(n, *x) > 1:
                continue
            if len({i % n for i in x} | {0}) > s:
                continue
            if not divisors_check(x, 2 * n):
                continue
            yield x, None


def cost_lift(n, m, base):
    return sum(
        math.prod(math.comb(n // m + c - 1, c) for c in collections.Counter(z).values())
        for z in base
    )


def compute(s, n, db):
    assert validq(s, n)
    b = maxrad(s, n)
    if n == 1:
        return {
            x: sig(x, n, b)
            for x in ([(0, 0, 1, 1)] if s == 5 else [(0, 0, 0, 1, 1), (1, 1, 1, 1, 1)])
        }
    if n >= 5 and phi[n] == n - 1:
        gen = prime_candidates(n, s, b)
    else:
        choices = []
        for m in divs(n):
            if (s, m) not in db or m == n:
                continue
            if not db[s, m]:
                return {}
            choices.append((cost_lift(n, m, db[s, m]), m))
        k, m = min(choices)
        gen = lift(n, s, m, db[s, m])
    d = {}
    for x, t0 in gen:
        sg = sig(x, n, b, t0)
        if sg:
            d[canonical(x, 2 * n)] = sg
    return d


def save(db, f):
    a = [
        [s, n, [[*x, *v] for x, v in sorted(d.items())]]
        for (s, n), d in sorted(db.items())
    ]
    with open(f, "w") as h:
        json.dump(a, h)


def read(f):
    with open(f) as h:
        return {
            (s, n): {tuple(z[:-2]): tuple(z[-2:]) for z in L}
            for s, n, L in json.load(h)
        }


if __name__ == "__main__":
    lim = int(sys.argv[1])
    out = sys.argv[2]
    db = {}
    for s in (3, 4, 5):
        for n in range(1, lim + 1):
            if not validq(s, n):
                continue
            start = time.perf_counter()
            db[s, n] = compute(s, n, db)
            print(
                s, n, len(db[s, n]), round(time.perf_counter() - start, 2), flush=True
            )
    save(db, out)
