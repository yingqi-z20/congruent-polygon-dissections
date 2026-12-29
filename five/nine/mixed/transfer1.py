"""Four positive and four negative six-cycles for type I.
The variables of each equation are L, M, H, V over Q[eta].
"""

from itertools import product
from math import gcd
import sympy as S

# x= [(r,s,t,u) x vector coefficients, ...] over Z[η], row sequence flattened
R = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
rot = lambda r, v: tuple(
    t
    for a, b in zip(v[::2], v[1::2])
    for t in (
        a * R[r % 6][0] + b * R[(r + 1) % 6][0],
        a * R[r % 6][1] + b * R[(r + 1) % 6][1],
    )
)
idx = lambda j: tuple(int(i == j * 2) for i in range(8))
add = lambda *a: tuple(sum(v) for v in zip(*a))
sub = lambda a, b: tuple(x - y for x, y in zip(a, b))


def form():
    return [
        (idx(a), s, t, add(idx(a), rot(2 * s, idx(2)), rot(2 * t, idx(3))))
        for a in [0, 1]
        for s, t in product([1, -1], repeat=2)
    ]


def plus():
    return [x[-1] for x in form() if x[1] * x[2] == (1 if x[0][0] else -1)]


def minus():
    return [x[-1] for x in form() if x[1] * x[2] != (1 if x[0][0] else -1)]


def clean(r):
    d = gcd(*r)
    if not d:
        return ()
    if next(t for t in r if t) < 0:
        d = -d
    return tuple(t // d for t in r)


def pivot(v):
    return next(i for i, t in enumerate(v) if t)


def elim(a, b, j):
    if not a or not a[j]:
        return a
    return clean([x * b[j] - y * a[j] for x, y in zip(a, b)])


def addrow(A, v):
    for b in A:
        v = elim(v, b, pivot(b))
    if not v or not any(v):
        return A
    v = clean(v)
    k = pivot(v)
    return tuple(sorted([elim(u, v, k) for u in A] + [v], key=pivot))


def append(A, v):
    return addrow(addrow(A, v), rot(1, v))


def can(A, r):
    return append(A, r) == A


def short(A):
    return [
        " ".join(
            (str(k) if k not in (1, -1) else "-" if k == -1 else "+") + s
            for k, s in zip(v, "LlMmHhVv")
            if k
        )
        for v in A
    ]


def ex():
    a, b = plus(), minus()
    from functools import cache

    seq = [append((), add(idx(0), idx(1), rot(3, idx(2)), rot(3, idx(3))))]

    @cache
    def go(l, t, A):
        if len(A) >= 6 and any(
            can(A, v)
            for v in [sub(idx(0), idx(1)), idx(2), idx(3)]
            + [sub(idx(3), rot(j, idx(2))) for j in range(6)]
        ):
            return
        if any(all(can(A, v) for v in z) for z in seq[:1]):
            return
        if l == 4:
            seq.append(A)
            return
        for i in t:
            rem = tuple(k for k in t if k != i)
            for j in range(6):
                go(l + 1, rem, append(A, sub(a[l], rot(j, b[i]))))

    go(0, tuple(range(4)), ())
    print(go.cache_info())
    for A in sorted(set(seq), key=lambda u: (len(u), u)):
        if any(len(z) < len(A) and all(can(A, v) for v in z) for z in seq):
            continue
        yield A


def prove():
    r = S.Symbol("r")
    h = S.sqrt(-3)
    e = (1 + h) / 2
    count = 0
    for G in ex():
        if len(G) == 2:
            assert any(
                can(G, f)
                for f in (
                    idx(3),
                    idx(2),
                    sub(idx(0), idx(1)),
                    add(idx(0), idx(1), rot(3, idx(2)), rot(3, idx(3))),
                )
            )
            continue
        assert len(G) == 4 and G[0][:4] == (1, 0, 0, 0) and G[2][:4] == (0, 0, 1, 0)
        L, M = [
            -sum((u[i] + u[i + 1] * e) * (r if i == 6 else 1) for i in [4, 6])
            for u in [G[0], G[2]]
        ]

        def conj(f):
            return f.subs(h, -h).subs(r, 1 / r)

        x = L - M
        X = conj(x)
        C = 1 + r - L - M
        q = 1 / r
        v = (X**2 - (1 + q**2) * x * X) * x * conj(C) + (
            q**2 * x**2 - (1 + q**2) * x * X
        ) * X * C
        z = S.cancel(v * r**4 / (9 * h * (r**4 + 1)), extension=h)
        assert any(
            S.cancel(z - i * (r**2 + k * r + 1), extension=h) == 0
            for i in [-1, 1]
            for k in [-1, 1]
        )
        count += 1
    assert count == 16
    print("exceptional pairs checked", count)


if __name__ == "__main__":
    prove()
