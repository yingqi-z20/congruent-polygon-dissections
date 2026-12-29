"""Exact reduction of eight singular modes at order 18. See 八维核.md.

Run without -O. With no arguments checks the angle list and all systems.
Use A or an integer from 0 to 18 to check one family only.
"""

from functools import cache
from itertools import combinations, product
from math import gcd
import sys
from six import System, p, mat, planes, space, eig, off, test
from four import null, canonical
from collections import defaultdict

cases8 = [((15, 3, 0, 1), (17,)), ((15, 3, 17), (1, 0))]


def C8(i):
    return System(*cases8[i])


def split(T, D=4):
    B = [defaultdict(lambda: T.zero) for d in range(D + 1)]
    for (_, i, j, h, k, _), f in T.schur(D):
        B[h + k][j, i] += f
    return B


seq = [11, 13, 15, 17, 1, 3, 5, 7]


def edges(T, B):
    U = [B[j, i] for i, j in zip(seq, seq[1:])]
    L = [B[i, j] for i, j in zip(seq, seq[1:])]
    return U, L


# First-, second- and fourth-order conditions in case A.
def sysa(T, B):
    A, M, _, C = B[1:5]
    I = [3, 15]
    J = [[2, 4], [14, 16]]
    Z = [8, 10]
    H = [[A[k, i] for k in l] for l, i in zip(J, I)]
    G = [[A[i, k] for k in l] for l, i in zip(J, I)]

    def L(v):
        return [v[1], -v[0]]

    def proj(X, v, u, l, r):
        return sum(
            v[i] * u[j] * X[s, t] for i, s in enumerate(l) for j, t in enumerate(r)
        )

    def block(X, l, r):
        return [X[s, t] for s in l for t in r]

    def prod(H, G):
        return [proj(M, L(h), L(g), l, l) for h, g, l in zip(H, G, J)]

    def common(C):
        return sum(
            (
                [proj(C, L(h), [1], l, [k]), proj(C, [1], L(g), [k], l)]
                for h, g, l in zip(H, G, J)
                for k in Z
            ),
            [],
        ) + [proj(C, L(H[i]), L(G[j]), J[i], J[j]) for i, j in ((0, 1), (1, 0))]

    def star(i):
        ids = [I[i]] + J[i]

        @cache
        def det(r, c, d):
            if not r:
                return T.zero + int(d == 0)
            return sum(
                (-1) ** k * B[f][r[0], y] * det(r[1:], c[:k] + c[k + 1 :], d - f)
                for k, y in enumerate(c)
                for f in range(1, min(4, d) + 1)
                if B[f][r[0], y]
            )

        return det(tuple(ids), tuple(ids), 6)

    E = block(M, Z, Z)
    Full = E + block(C, Z, Z)
    D = [star(i) for i in range(2)]
    yield "r4", Full + prod(H, G) + D + common(C)
    g = sum(G, [])
    h = sum(H, [])
    for label, F, Q in [
        ("g", g, [proj(M, L(v), [1], l, [k]) for v, l in zip(H, J) for k in l]),
        ("h", h, [proj(M, [1], L(v), [k], l) for v, l in zip(G, J) for k in l]),
    ]:
        yield label + "2", F + Full + D
        extra = []
        for i, l in zip(I, J):
            for j, k in product(l, l):
                if label == "g":
                    extra.append(A[j, i] * B[3][i, k] - M[i, i] * M[j, k])
                else:
                    extra.append(A[i, j] * B[3][k, i] - M[i, i] * M[k, j])
        yield label + "1", F + Q + extra + [M[8, 8] * M[10, 10] - M[8, 10] * M[10, 8]]

        def cross(i, v, k):
            h, j = v
            if label == "g":
                return (
                    A[h, i] * C[j, k]
                    - A[j, i] * C[h, k]
                    + B[3][h, i] * M[j, k]
                    - B[3][j, i] * M[h, k]
                )
            else:
                return (
                    A[i, h] * C[k, j]
                    - A[i, j] * C[k, h]
                    + B[3][i, h] * M[k, j]
                    - B[3][i, j] * M[k, h]
                )

        K = [cross(i, v, k) for i, v in zip(I, J) for k in sum(J, [])]
        yield label + "0", F + Q + extra + K

    def detm(l):
        i, j = l
        return M[i, i] * M[j, j] - M[i, j] * M[j, i]

    A00 = [M[i, i] for i in I]
    A11 = [detm(l) for l in J]
    A10 = sum((block(M, l, l) for l in J), [])
    yield "r0a", g + h + E + A00
    yield "r0b", g + h + E + A11
    yield "r0c", g + h + A00 + A11
    yield "r0d", g + h + A10


# Factor all tridiagonal minors and cover the required zero sets.
def enum_minors(n=8, d=5):
    pairs = list(combinations(range(n), d))
    for r in pairs:
        for c in pairs:
            if any(abs(i - j) > 1 for i, j in zip(r, c)):
                continue
            ed = []
            seg = []
            for i, j in zip(r, c):
                if i == j:
                    if seg and seg[-1][1] == i - 1:
                        seg[-1] = seg[-1][0], i
                    else:
                        seg.append((i, i))
                elif i == j + 1:
                    ed.append(j)
                else:
                    ed.append(n - 2 - i)
            yield frozenset(ed), seg


def minimal(xs):
    out = []
    for x in sorted(set(xs), key=lambda x: (len(x), sorted(x))):
        if not any(y <= x for y in out):
            out.append(x)
    return out


def monomials(xs, A, n=8):
    for e, s in xs:
        if e & A:
            continue
        h = []
        for i, j in s:
            for k in range(i, j + 1):
                if k == j or k in A or n - 2 - k in A:
                    h.append(min((i, k), (n - 1 - k, n - 1 - i)))
                    i = k + 1
        yield frozenset(h)


def hit(Cs):
    if not Cs:
        yield frozenset()
        return
    for t in sorted(Cs[0]):
        for H in hit([c for c in Cs if t not in c]):
            yield H | {t}


def enum(n=8, d=5):
    xs = list(enum_minors(n, d))
    for k in range(n - 1 - (d - 1), n):
        for e in combinations(range(n - 1), k):
            m = minimal(monomials(xs, set(e), n))
            hy = minimal(hit(m))
            for h in hy:
                yield e, sorted(h)


def filter0(n=8, d=5):
    covered = []
    for e, h in enum(n, d):
        E = set(e)

        def contains(s, t):
            if not E.issuperset(s):
                return False
            for q in t:
                js = next(monomials([(set(), [q])], E, n))
                if set(h).isdisjoint(js):
                    return False
            return True

        if not any(contains(s, t) for s, t in covered):
            covered.append((e, h))
            yield e, h


def intervals(B):
    @cache
    def det(i, j):
        if i > j:
            return T0 + 1
        d = B[seq[i], seq[i]] * det(i + 1, j)
        if i < j:
            d -= B[seq[i + 1], seq[i]] * B[seq[i], seq[i + 1]] * det(i + 2, j)
        return d

    T0 = B[seq[0], seq[0]] * 0
    return det


def sysb(T, B):
    U, L = edges(T, B)
    det = intervals(B)
    for E, A in filter0():
        F = [t for i in E for t in (U[i], L[6 - i])] + [
            t for i, j in A for t in (det(i, j), det(7 - j, 7 - i))
        ]
        yield E, A, F


def extra(T, B, h):
    # Degree 12 in a 5 by 5 minor.
    b, c = B[2], B[4]
    rows = (11, 13, 1, 5, 15)
    cols = (11, 15, 3, 5, 17)
    if h == 17:
        rows, cols = cols, rows

    def minor(rows, cols, h):
        if not rows:
            return T.zero + int(h == 0)
        return sum(
            (-1) ** q
            * (
                b[rows[0], col] * minor(rows[1:], cols[:q] + cols[q + 1 :], h)
                + (
                    c[rows[0], col] * minor(rows[1:], cols[:q] + cols[q + 1 :], h - 1)
                    if h
                    else T.zero
                )
            )
            for q, col in enumerate(cols)
        )

    minor = cache(minor)
    return minor(rows, cols, 1)


def exceptions(T, i):
    a = T.pows
    if i:
        return [[1, -a[1], 0, 0, -1, a[1]], [1, -1, 1, -1, 0, 0]]

    def ab(E, r):
        c = sum(a[x % 18] for x in E)
        return [c, -a[r] * sum(a[-x % 18] for x in E)]

    ans = []
    for r in (0, 2):
        ans.append(ab([0, 0], r) + ab([0, 1], r) + ab([0, r - 1 + 9], r))
    for l in (3, -3):
        ans.append(ab([0], 0) + ab([l, 10], 0) + ab([l, -1], 0))
    for l in (3, -3):
        ans.append(ab([0], 2) + ab([1 - l, 9], 2) + ab([1 - 2 * l, 9], 2))
    return ans


def check_family(i, which=None):
    T = C8(i)
    assert T.ker == sorted(seq if i else [2, 3, 4, 8, 10, 14, 15, 16])
    assert all(len(T.l[j]) == 1 for j in T.ker)
    U = planes(T, 2 if i else 0)
    assert all(mat(V, p).rank() == 2 for V in U)
    ex = exceptions(T, i)
    ranks = [test(T, [u % p for u in v]) for v in ex]
    print("family", "AB"[i], T.angs, T.ker, "exceptions", ranks, flush=True)
    assert ranks == ([4, 4] if i else [4, 4, 5, 5, 5, 5])
    B = split(T)

    def systems():
        if not i:
            for name, F in sysa(T, B):
                yield name, F, 14
            return
        families = list(sysb(T, B[2]))
        assert len(families) == 19
        for h, (e, y, F) in enumerate(families):
            if which is not None and h != which:
                continue
            more = h in (11, 17)
            if more:
                F.append(extra(T, B, h))
            yield str((h, e, y)), F, 22 if more else 12

    found = set()
    for label, F, d in systems():
        print(label, flush=True)
        X = space(T, F, U, d, 2)
        if X is None:
            print("zero residual")
            continue
        roots = list(eig(X))
        pts = [v for v in roots if off(v, U)]
        K = [test(T, v) for v in pts]
        inds = []
        for v, k in zip(pts, K):
            if k < 4:
                continue
            hits = [j for j, r in enumerate(ex) if mat([v, r], p).rank() == 1]
            assert len(hits) == 1
            inds += hits
            found.update(hits)
        print(
            "joint",
            len(roots),
            "outside",
            len(pts),
            "ranks",
            dict(sorted((k, K.count(k)) for k in set(K))),
            "lines",
            sorted(inds),
            flush=True,
        )
    if which is None:
        assert found == set(range(len(ex)))


def angles():
    for m in (1, 2, 3, 6, 9, 18):
        seen = set()
        for a, b, c in product(range(m), repeat=3):
            if a > b or gcd(m, a, b, c) != 1:
                continue
            for A, B in (((0, a, b), (0, c)), ((0, a, b, c), (0,))):
                if len(A) == 4 and b > c:
                    continue
                n = null(m, A, B)
                if n <= 4 or (m == 18 and n == 6):
                    continue
                seen.add((n, canonical(m, A, B)))
        target = set()
        if m == 18:
            target |= {(8, canonical(m, A, B)) for A, B in cases8}
        if m in (9, 18):
            target.add((2 * m // 3, canonical(m, (0, 1, m // 3, 2 * m // 3), (0,))))
        assert seen == target
        print("m", m, "remaining", sorted(seen))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        angles()
        check_family(0)
        check_family(1)
        print("all systems checked")
    elif sys.argv[1] == "A":
        check_family(0)
    else:
        i = int(sys.argv[1])
        assert 0 <= i < 19
        check_family(1, i)
