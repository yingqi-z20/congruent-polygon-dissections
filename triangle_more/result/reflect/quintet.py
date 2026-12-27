from collections import Counter
from fractions import Fraction as Rat
from itertools import permutations
from functools import lru_cache

ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
ROOTS = [tuple(int(j == i) for j in range(4)) for i in range(4)] + [(-1, -1, -1, -1)]


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def sub(x, y):
    return add(x, neg(y))


def scl(x, u):
    return tuple(a * u for a in x)


def mul(x, y):
    t = [0] * 5
    for i, a in enumerate(x):
        if not a:
            continue
        for j, b in enumerate(y):
            if b:
                t[(i + j) % 5] += a * b
    return tuple(z - t[4] for z in t[:4])


def sigma(x, k):
    t = [0] * 5
    for i, a in enumerate(x):
        t[(k * i) % 5] = a
    return tuple(z - t[4] for z in t[:4])


@lru_cache(None)
def inv(x):
    u = mul(sigma(x, 2), mul(sigma(x, 3), sigma(x, 4)))
    n = mul(x, u)
    assert n[0] and n[1:] == ZERO[1:]
    return scl(u, Rat(1, n[0]))


def div(x, y):
    return mul(x, inv(y))


def scale(A, u):
    return tuple(mul(x, u) for x in A)


def minus(A, B):
    return tuple(sub(a, b) for a, b in zip(A, B))


def det():
    d = Counter()
    for p in permutations(range(5)):
        a = (-1) ** sum(p[i] > p[j] for i in range(5) for j in range(i + 1, 5))
        row = [ZERO] * 3
        for i in range(5):
            j = (p[i] - i) % 5
            if j > 1:
                row[j - 2] = add(row[j - 2], ROOTS[i])
        d[tuple(row)] += a
    return {k: v for k, v in d.items() if v}


def normalized(r):
    return scale(r, inv(next(x for x in r if x != ZERO)))


def pivot(r):
    return next(j for j, x in enumerate(r) if x != ZERO)


def reduce(P, r):
    j = pivot(r)
    d = Counter()
    for x, a in P.items():
        z = minus(x, scale(r, x[j]))
        d[z] += a
    return {k: v for k, v in d.items() if v}


def compute():
    P = det()
    planes = set()
    lines = set()
    print("terms", len(P))
    x = max(P, key=lambda k: abs(P[k]))
    H = {normalized(minus(x, u)) for u in P if P[u] * P[x] < 0}
    print("planes", len(H))
    for r in H:
        k = pivot(r)
        Q = reduce(P, r)
        if not Q:
            planes.add(r)
            continue
        y = max(Q, key=lambda k: abs(Q[k]))
        V = {normalized(minus(y, v)) for v in Q if Q[v] * Q[y] < 0}
        for s in V:
            j = pivot(s)
            i = 3 - j - k
            u = [ZERO] * 3
            u[i] = ONE
            u[j] = neg(s[i])
            u[k] = neg(add(r[i], mul(r[j], u[j])))
            t = normalized(u)
            if t in lines or reduce(Q, s):
                continue
            lines.add(t)
    return planes, lines


def transform(T, b, k):
    f = [sigma(T[(k * i + b) % 5], pow(k, -1, 5)) for i in range(5)]
    w = div(sub(f[1], f[0]), sub(ROOTS[1], ONE))
    t = tuple(sub(sub(f[i], f[0]), mul(w, sub(ROOTS[i], ONE))) for i in range(2, 5))
    return normalized(t)


def classify(h):
    S = sub(ONE, ROOTS[h])
    T = [ZERO, ZERO, ZERO, ONE, neg(ROOTS[h])]
    T = [sub(scl(t, 5), S) for t in T]
    D = []
    for j in range(5):
        U = Counter()
        for p in permutations(range(5)):
            a = (-1) ** sum(p[i] > p[k] for i in range(5) for k in range(i + 1, 5))
            row = [ZERO] * 2
            for i, k in enumerate(p):
                b = k == 4
                c = j if b else k
                row[b] = add(row[b], mul(ROOTS[i], T[(c - i) % 5]))
            U[tuple(row)] += a
        D.append({k: v for k, v in U.items() if v})
    P = max(D, key=len)
    x = max(P, key=lambda z: abs(P[z]))
    H = {normalized(minus(x, u)) for u in P if P[x] * P[u] < 0}
    print(h, "counts", list(map(len, D)), "candidate", len(H))
    K = set()
    for r in H:
        if ZERO not in r and all(not reduce(Q, r) for Q in D):
            K.add(div(neg(r[0]), r[1]))
    print("survive", K)
    return K


if __name__ == "__main__":
    assert __debug__
    planes, lines = compute()
    assert not planes and len(lines) == 20
    orbits = []
    for h in (2, 4):
        T = ZERO, ZERO, ZERO, ONE, neg(ROOTS[h])
        orbit = {transform(T, b, k) for b in range(5) for k in range(1, 5)}
        orbits.append(orbit)
        assert len(orbit) == 10
        assert classify(h) == {ONE}
    assert orbits[0] | orbits[1] == lines
    print("Checked 20 lines in two orbits and both reflection tests.")
