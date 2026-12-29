"""Six singular modes at order 18. Arithmetic for the large-prime test.

Run without -O, with python-flint 0.9.0. See 大素数检验.md for the
collision argument and 六维核.md for the hypotheses on Taylor blocks.
"""

from functools import cache
from itertools import combinations, permutations, product
from math import factorial, gcd
from collections import defaultdict
import flint

p = 513 * (1 << 220) + 1
q = 58 * p + 1
assert 66**36 < p
assert pow(7, p // 2, p) == p - 1 and (1 << 220) ** 2 > p
assert pow(2, q - 1, q) == 1 and gcd(pow(2, 58, q) - 1, q) == 1 and p * p > q
z = pow(11, (p - 1) // 18, p)
assert len(set(pow(z, j, p) for j in range(18))) == 18
assert (z**6 - z**3 + 1) % p == 0


def mat(A, p):
    return flint.fmpz_mod_mat(A, flint.fmpz_mod_ctx(int(p)))


def prodmat(A, v):
    return [u * v[0] + w * v[1] for u, w in A]


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


class System:
    def __init__(self, positive, negative, m=18, root=z):
        self.m = m
        self.angs = positive + negative
        self.kind = len(positive)
        self.p = p
        self.z = root
        self.pows = [pow(root, i, p) for i in range(m)]
        self.ctx = flint.fmpz_mod_mpoly_ctx.get(tuple("x%d" % i for i in range(6)), p)
        self.v = self.ctx.gens()
        self.zero = self.v[0] * 0
        self.moves = [(self.zero, self.zero)] * 2 + [
            (self.v[i], self.v[i + 1]) for i in range(0, 6, 2)
        ]
        self.M = []
        self.inv = []
        self.l = []
        self.r = []
        for j in range(m):
            A, B, C, D = [
                sum(
                    self.pows[(s * aj * j) % m]
                    for i, aj in enumerate(self.angs)
                    if (i >= self.kind) == k
                )
                % p
                for s, k in ((1, 0), (1, 1), (-1, 1), (-1, 0))
            ]
            self.M.append(((A, B), (C, D)))
            d = (A * D - B * C) % p
            if d:
                t = pow(d, -1, p)
                self.inv.append(((D * t % p, -B * t % p), (-C * t % p, A * t % p)))
                self.l.append([])
                self.r.append([])
            elif A:
                self.inv.append(((pow(A, -1, p), 0), (0, 0)))
                self.l.append([(-C, A)])
                self.r.append([(-B, A)])
            else:
                assert not (B or C or D)
                self.inv.append(((0, 0), (0, 0)))
                self.l.append([(1, 0), (0, 1)])
                self.r.append([(1, 0), (0, 1)])
        self.ker = [j for j in range(m) if self.l[j]]

    @cache
    def term(self, j, h, l):
        p, m = self.p, self.m
        A = [[self.zero, self.zero], [self.zero, self.zero]]
        for i, (aj, (u, v)) in enumerate(zip(self.angs, self.moves)):
            for s in range(2):
                b = s ^ (i >= self.kind)
                q = (
                    self.pows[(aj * j * (1 - 2 * s)) % m]
                    * pow(factorial(h) * factorial(l), -1, p)
                    % p
                )
                A[s][b] = A[s][b] + (u**h * v**l) * q
                u, v = v, u
        return A

    def column(self, D, j0, R, rhs=None):
        X = {(0, 0): [self.zero + t for t in R]}
        p, m = self.p, self.m
        for d in range(D + 1):
            for h in range(d + 1):
                l = d - h
                k = (j0 + h - l) % m
                if not d and rhs is None:
                    continue
                g = [self.zero, self.zero]
                for i, f in product(range(h + 1), range(l + 1)):
                    if not i + f:
                        continue
                    Y = prodmat(self.term((k - i + f) % m, i, f), X[h - i, l - f])
                    for s in range(2):
                        g[s] = g[s] + Y[s]
                if rhs is not None:
                    for s, (u, v) in enumerate((rhs[0], rhs[0][::-1])):
                        g[s] = g[s] - rhs[1][s] * (u**h * v**l) * pow(
                            factorial(h) * factorial(l), -1, p
                        )
                X[h, l] = [-t for t in prodmat(self.inv[k], g)]
                for no, L in enumerate(self.l[k]):
                    yield (j0, k, h, l, no), dot(L, g)

    def schur(self, D):
        for j in self.ker:
            for num, R in enumerate(self.r[j]):
                for a, v in self.column(D, j, R):
                    yield (num,) + a, v


def repseq(h):
    return tuple(k for k, u in enumerate(h) for _ in range(u))


def matrices(n, p, fs, nmax, verbose=False):
    """Reduce monomials one degree at a time, retaining multiplication maps."""
    polys = defaultdict(list)
    for f in fs:
        if not f:
            continue
        c = {repseq(h): int(v) for h, v in f.to_dict().items()}
        deg = f.total_degree()
        assert min(map(len, c)) == max(map(len, c)) == deg
        polys[deg].append(c)
    free = [()]
    mult = []
    # mult[d][i] matrix sized len(free(d-1)) x len(free(d)) for x_i
    mult.append(None)
    for d in range(1, nmax + 1):
        keys = {tuple(sorted((i,) + k)) for i in range(n) for k in free}
        keys = sorted(keys)
        ix = {k: i for i, k in enumerate(keys)}
        z = len(keys)
        # S relations via x_i x_j u
        idx = [[ix[tuple(sorted((i,) + k))] for k in free] for i in range(n)]
        rows = []
        if d >= 2:
            for i, j in combinations(range(n), 2):
                for x, y in zip(mult[d - 1][i], mult[d - 1][j]):
                    if (
                        len(x) == 1
                        and len(y) == 1
                        and x[0][1] == y[0][1]
                        and idx[j][x[0][0]] == idx[i][y[0][0]]
                    ):
                        continue
                    a = [0] * z
                    for t, v in x:
                        a[idx[j][t]] = v
                    for t, v in y:
                        a[idx[i][t]] = (a[idx[i][t]] - v) % p
                    if any(a):
                        rows.append(a)

        @cache
        def reduce(key):
            if not key:
                return [(0, 1)]
            out = defaultdict(int)
            for t, v in reduce(key[:-1]):
                for c, w in mult[len(key)][key[-1]][t]:
                    out[c] += v * w
            return [(t, v % p) for t, v in out.items() if v % p]

        for f in polys[d]:
            a = [0] * z
            for k, v in f.items():
                for c, w in reduce(k[:-1]):
                    j = idx[k[-1]][c]
                    a[j] = (a[j] + v * w) % p
            if any(a):
                rows.append(a)
        if verbose:
            print("d", d, "rows", len(rows), "cols", z, end=" ", flush=True)
        if rows:
            R, rk = mat(rows, p).rref()
            mr = R.entries()
            R = [[int(el) for el in mr[i * z : (i + 1) * z]] for i in range(rk)]
        else:
            rk = 0
            R = []
        piv = {next(i for i, b in enumerate(row) if b): row for row in R}
        keep = [i for i in range(z) if i not in piv]
        to = {i: j for j, i in enumerate(keep)}

        def column(i):
            if i in to:
                return [(to[i], 1)]
            row = piv[i]
            return [(j, p - row[u]) for j, u in enumerate(keep) if row[u]]

        mult.append([[column(t) for t in row] for row in idx])
        free = [keys[i] for i in keep]
        if verbose:
            print("dim", len(free), flush=True)
        yield d, free, mult
        if not free:
            return


def conditions4(T):
    R = T.m
    assert R == 18 and len(T.ker) == 6
    ep = 1 in T.ker
    pairs = [
        ((i + (0 if ep else 3) - 1) % R, (i + (0 if ep else 3) + 1) % R)
        for i in range(0, R, 6)
    ]
    mid = 0 if ep else 1
    B, C = {}, {}
    for (_, i, j, h, l, _), f in T.schur(4):
        assert h + l in (2, 4)
        target = B if h + l == 2 else C
        assert (j, i) not in target
        target[j, i] = f
    zero = T.zero

    def block(t, u=B, x=None):
        i, j = pairs[t]
        k, l = pairs[t if x is None else x]
        return (
            u.get((i, k), zero),
            u.get((i, l), zero),
            u.get((j, k), zero),
            u.get((j, l), zero),
        )

    def det(t):
        a, b, c, d = block(t)
        return a * d - b * c

    base = []
    side = [t for t in range(3) if t != mid]

    def adj(t):
        a, b, c, d = block(t)
        return d, -b, -c, a

    def mul(A, B):
        a, b, c, d = A
        e, f, g, h = B
        return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h

    def ar(t):
        a, b, c, d = mul(adj(t), block(t, C))
        return a + d

    def b(*args):
        return list(block(*args))

    def allblocks(H, u):
        return sum([b(t, u, x) for t in H for x in H], [])

    NoSide = base + allblocks(side, B)
    NoMid = base + b(mid) + [det(t) for t in side]
    yield "all", NoSide + b(mid)
    S4 = allblocks(side, C)
    yield "m2", NoSide + S4
    sideidx = pairs[side[0]] + pairs[side[1]]
    mins = [
        C.get((i, k), zero) * C.get((j, l), zero)
        - C.get((i, l), zero) * C.get((j, k), zero)
        for i, j in combinations(sideidx, 2)
        for k, l in combinations(sideidx, 2)
    ]
    yield "m1", NoSide + [det(mid)] + [f for f in mins if f]
    G = NoMid + b(mid, C)
    for i, j in permutations(side):
        G += list(mul(adj(i), block(i, C, mid))) + list(mul(block(mid, C, i), adj(i)))
        G.append(ar(i))
        G += list(mul(mul(adj(i), block(i, C, j)), adj(j)))
    yield "s1", [f for f in G if f]


def cm(A):
    a, k = A.rref()
    if k:
        return mat(a.tolist()[:k], p)


def nulls(A):
    R, r = A.rref()
    rows = [[int(q) for q in row] for row in R.tolist()[:r]]
    piv = [next(i for i, b in enumerate(row) if b) for row in rows]
    return [
        [
            (-rows[piv.index(i)][j]) % p if i in piv else int(i == j)
            for i in range(A.ncols())
        ]
        for j in range(A.ncols())
        if j not in piv
    ]


def ms(L, n):
    A = [[0] * n for _ in L]
    for j, row in enumerate(L):
        for i, b in row:
            A[j][i] = b
    return mat(A, p)


def mlin(M, h):
    R = M[0] * 0
    for x, a in zip(M, h):
        if a:
            R = R + x * int(a)
    return R


def pivids(R):
    return [next(i for i, b in enumerate(row) if b) for row in R.tolist()]


def restrict(A, ids):
    return mat([[int(row[j]) for j in ids] for row in A.tolist()], p)


def space(T, F, U, d, exp=2):
    D = list(matrices(6, p, F, d))
    print("dim", [len(L) for k, L, t in D], flush=True)
    if len(D) < d or not D[-1][1]:
        return None
    m = D[-1][2]

    @cache
    def matx(k):
        return [ms(t, len(D[k - 1][1])) for t in m[k]]

    def ideal(k):
        V = None
        for P in U:
            A = nulls(mat(P, p))
            for _ in range(exp):
                Y = []
                for a in A:
                    H = mlin(matx(k), a)
                    Y.extend((H if V is None else V * H).tolist())
                V = cm(mat(Y, p))
                k += 1
                if V is None:
                    return
        return V

    S = ideal(d - len(U) * exp)
    if S is None:
        return
    A = [S * B for B in matx(d)]
    R = cm(mat([row for u in A for row in u.tolist()], p))
    if R is None:
        return
    ids = pivids(R)
    print("dim residual", S.nrows(), R.nrows(), flush=True)
    assert S.nrows() == R.nrows()
    B = [restrict(x, ids) for x in A]
    L = mlin(B, (1, 5, 24, 22, 11, 9))
    for v in range(10):
        if L.det():
            break
        L = L + mlin(B, [v**t for t in range(6)])
    return [u * L.inv() for u in B]


def eig(X, V=None, j=0, res=[]):
    n = X[0].nrows()
    if V is None:
        V = mat([[int(h == k) for k in range(n)] for h in range(n)], p)
    if j == 7:
        yield tuple(res[1:])
        return
    A = mlin(X, (9, 2, 31, 46, 1, 91)) if j == 0 else X[j - 1]
    # find all values a such that (A-a I)V has nonempty kernel. V has independent columns.
    ids = pivids(V.transpose().rref()[0])
    S = restrict(V.transpose(), ids).transpose()
    U = A * V
    R = restrict(U.transpose(), ids).transpose() * S.inv()
    cp = R.charpoly()
    g = cp.context().gen()
    roots = cp.roots()
    assert len({int(a) for a, _ in roots}) == cp.gcd(g.pow_mod(p, cp) - g).degree()
    for t, r in sorted(roots, key=lambda item: int(item[0])):
        assert not cp(t)
        a = int(t)
        G = nulls(U - V * a)
        if G:
            yield from eig(X, V * mat(G, p).transpose(), j + 1, res + [a])


def off(pt, U):
    return all(mat(P + [list(pt)], p).rank() == 3 for P in U)


def test(T, pt):
    # angle circular group, f exponent root order p
    X = pow(2, 58, q)
    assert X != 1 and pow(X, p, q) == 1
    m = T.m
    a = T.angs
    M = []
    for i in range(m):
        for k in range(2):
            row = [0] * (2 * m)
            for j, h in enumerate(a):
                b = (i + (1 - 2 * k) * h) % m * 2 + (k ^ (j >= T.kind))
                val = 0 if j < 2 else pt[2 * (j - 2) + k]
                row[b] = (row[b] + pow(X, val * T.pows[i] % p, q)) % q
            M.append(row)
    return 2 * m - mat(M, q).rank()


def planes(T, i):
    z = T.pows
    return [
        (
            [[0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1]],
            [[0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 1, 0]],
        ),
        (
            [[1, 0, -1, 0, 0, 0], [0, 1, 0, -1, 0, 0]],
            [[1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0]],
        ),
        (
            [[1, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0]],
            [[1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1]],
        ),
        (
            [[1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1]],
            [[0, z[3], z[6], 0, 1, 0], [z[15], 0, 0, z[12], 0, 1]],
        ),
    ][i]


canon = [
    ((15, 3, 0, 2), (16,)),
    ((15, 3, 16, 7), (0,)),
    ((15, 3, 16), (2, 0)),
    ((17, 8, 0), (3, 15)),
]


def exceptions(T, i):
    a = T.pows
    return (
        [],
        [[1 + a[16], 1 + a[2], 1 - a[16], 1 - a[2], 2, 2]],
        [[1, -a[2], 0, 0, -1, a[2]], [1, -1, 1, -1, 0, 0]],
        [],
    )[i]


def angles():
    from four import canonical, null

    expected = {canonical(18, A, B) for A, B in canon}
    assert len(expected) == 4
    result = set()
    for a, b, c in product(range(18), repeat=3):
        if a > b or gcd(18, a, b, c) != 1:
            continue
        for A, B in (((0, a, b, c), (0,)), ((0, a, b), (0, c))):
            if len(A) == 4 and b > c:
                continue
            if null(18, A, B) == 6:
                result.add(canonical(18, A, B))
    assert result == expected
    print("angles", sorted(result))


def verify(i):
    T = System(*canon[i])
    assert T.ker == ([2, 4, 8, 10, 14, 16] if i == 0 else [1, 5, 7, 11, 13, 17])
    assert all(len(T.l[j]) == 1 for j in T.ker)
    print("type", i + 1, T.angs, T.kind, T.ker, flush=True)
    U = planes(T, i)
    assert all(mat(P, p).rank() == 2 for P in U)
    ex = exceptions(T, i)
    for name, F in conditions4(T):
        print(name, len(F), flush=True)
        X = space(T, F, U, 11, 2)
        if X is None:
            print("zero residual")
            continue
        candidates = list(eig(X))
        bad = [pt for pt in candidates if off(pt, U)]
        R = [test(T, pt) for pt in bad]
        print(
            "joint",
            len(candidates),
            "outside",
            len(bad),
            "nullities",
            sorted(R),
            flush=True,
        )
        for pt, k in zip(bad, R):
            if k >= 4:
                assert any(mat([pt, row], p).rank() == 1 for row in ex)


if __name__ == "__main__":
    print("p", p, "q", q, "root", z)
    angles()
    for index in range(4):
        verify(index)
    print("all four systems checked")
