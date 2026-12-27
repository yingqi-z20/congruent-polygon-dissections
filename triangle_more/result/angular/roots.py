"""剩余大素因子情形的模七根计数。"""

from large import *
import numpy as np
from flint import nmod_poly

one = np.uint64(0x1111111111111111)
high = np.uint64(0x8888888888888888)
seven = np.uint64(0x7777777777777777)


def add(a, b):
    z = a + b
    return z - (((z + one) & high) >> np.uint64(3)) * np.uint64(7)


def neg(a):
    return add(seven - a, np.uint64(0))


def matches(A, B):
    # 列出全部 (i,j) 使 A[i]=B[j]。
    if len(A) > len(B):
        i, j = matches(B, A)
        return j, i
    perm = np.argsort(A)
    a = A[perm]
    lo = np.searchsorted(a, B)
    mask = lo < len(a)
    idx = np.flatnonzero(mask)
    lo = lo[idx]
    keep = a[lo] == B[idx]
    j = idx[keep]
    lo = lo[keep]
    hi = np.searchsorted(a, B[j], side="right")
    cnt = hi - lo
    shift = np.cumsum(cnt) - cnt
    ids = np.arange(cnt.sum()) + np.repeat(lo - shift, cnt)
    return perm[ids], np.repeat(j, cnt)


def pack(a):
    a = np.asarray(a) % 7
    assert a.shape[1] == 16
    return a.astype(np.uint64) @ (
        np.uint64(1) << (np.arange(16, dtype=np.uint64) * np.uint64(4))
    )


def primitive_reps(d):
    seen = set()
    for u in range(d):
        if math.gcd(u, d) > 1 or u in seen:
            continue
        yield u
        seen.update(u * pow(7, j, d) % d for j in range(ord7(d)))


def phi_poly(t):
    return nmod_poly([int(v) for v in fmpz_poly.cyclotomic(t)], 7)


class Field:
    def __init__(self, p, d):
        N = p * d
        f = next(f for f, j in phi_poly(N).factor()[1])
        a = nmod_poly([0, 1], 7)
        h = f.degree()
        assert phi_poly(N) % f == 0 and f[h] == 1
        assert pow(a, N, f) == 1 and all(
            pow(a, N // r, f) != 1 for r in divs(N) if r > 1 and phi[r] == r - 1
        )
        assert h == ord7(N)
        # 16 个线性坐标只用于将必须相等的两个域元素放进同一个桶。
        # 即使它们不分离全部元素，所得根数仍为上界。
        rng = np.random.default_rng(100000 * p + d)
        T = np.zeros((N, 16), dtype=np.int32)
        if h <= 16:
            T[:h, :h] = np.eye(h, dtype=np.int32)
        else:
            T[:h] = rng.integers(0, 7, (h, 16))
        v = np.array([(-int(f[i])) % 7 for i in range(h)], dtype=np.int32)
        assert h * 36 < 2**31
        for i in range(h, N):
            T[i] = (v @ T[i - h : i]) % 7
        self.d = d
        self.p = p
        self.h = h
        self.T = T
        # 下列小表为 λ^a 的精确系数，用于识别零和。λ=α^p。
        self.powers = []
        for i in range(d):
            t = pow(a, p * i, f)
            self.powers.append([int(t[j]) for j in range(h)])
        self.powers = np.asarray(self.powers, dtype=np.int32)
        self.memo = {}

    def values(self, beta):
        # beta 是一组 (系数, λ 的指数)，本函数返回 β θ^y (0≤y<p) 的投影，θ=α^d。
        if beta not in self.memo:
            D = np.arange(self.p) * self.d
            L = sum(c * self.T[(self.p * e + D) % (self.p * self.d)] for c, e in beta)
            self.memo[beta] = pack(L)
        return self.memo[beta]

    def coefficients(self, beta):
        return sum(c * self.powers[e] for c, e in beta) % 7


def masks(active, coef):
    # 令活跃系数按 y 的取值分组，各组和都为零。这种分组由跨度引理不可能。
    # 2 至 5 个非零系数，每组大小至少 2。
    if np.any(sum(coef) % 7):
        return []
    allset = [tuple(range(len(active)))]
    M = [allset]
    if len(active) >= 4:
        for a, b in itertools.combinations(range(len(active)), 2):
            if not np.any((coef[a] + coef[b]) % 7):
                M.append(
                    [(a, b), tuple(i for i in range(len(active)) if i != a and i != b)]
                )
    return M


def solve(T, beta):
    # 只保留活跃位置，首个位置平移到零。
    coef = [T.coefficients(b) for b in beta]
    act = [j for j, v in enumerate(coef) if np.any(v)]
    if len(act) < 2:
        return act, None
    p = T.p
    arrays = [T.values(beta[i]) for i in act]
    z = arrays[0][0]
    A = arrays[1]
    if len(act) > 2:
        B = arrays[2]
    if len(act) == 2:
        Y = [np.flatnonzero(add(z, A) == 0)]
    elif len(act) == 3:
        i, j = matches(A, neg(add(z, B)))
        Y = [i, j]
    elif len(act) == 4:
        C = arrays[3]
        x, t = matches(add(A[:, None], B[None, :]).ravel(), neg(add(z, C)))
        Y = [x // p, x % p, t]
    else:
        assert len(act) == 5
        C, D = arrays[3:]
        x, t = matches(
            add(A[:, None], B[None, :]).ravel(),
            neg(add(add(z, C)[:, None], D[None, :])).ravel(),
        )
        Y = [x // p, x % p, t // p, t % p]
    if not len(Y[0]):
        return act, None
    Y = np.stack([np.zeros_like(Y[0])] + Y)
    for M in masks(act, [coef[i] for i in act]):
        eq = np.ones(Y.shape[1], dtype=np.bool_)
        for part in M:
            for i in part[1:]:
                eq &= Y[i] == Y[part[0]]
        Y = Y[:, ~eq]
    return act, Y if Y.shape[1] else None


@lru_cache(None)
def inverses(p):
    return np.asarray([0] + [pow(i, -1, p) for i in range(1, p)], dtype=np.int64)


def normalize(V, p):
    # V 含原点 0 和其他位置的模 p 坐标。至少三个位置须不同。
    A = V[1:]
    k = np.zeros(A.shape[1], dtype=np.int64)
    for row in A[::-1]:
        k = np.where(row == 0, k, row)
    valid = np.any((A != 0) & (A != k), axis=0)
    if not np.any(valid):
        return None
    U = (A[:, valid] * inverses(p)[k[valid]]) % p
    assert p ** len(A) < 2**63
    return np.array([p**j for j in range(len(A))], dtype=np.int64) @ U


def expand_points(Y, act, s, p, Z):
    # 恢复被平移的所有位置，以及系数恰好为零的自由位置。
    if Y is None:
        return
    free = [j for j in range(1, s) if j not in act]
    if 0 not in act:
        free.append(-1)
    width = Y.shape[1]
    total = p ** len(free)
    step = max(1, 200000 // width)
    for start in range(0, total, step):
        labels = np.arange(start, min(start + step, total), dtype=np.int64)
        V = np.zeros((s, len(labels), width), dtype=np.int64)
        delta = 0
        for j in free:
            if j == -1:
                delta = (labels % p)[:, None]
            else:
                V[j] = (labels % p)[:, None]
            labels = labels // p
        for i, j in enumerate(act):
            V[j] = (Y[i] + delta) % p
        V = V.reshape(s, -1)
        mask = np.ones(V.shape[1], dtype=np.bool_)
        for i, j in itertools.combinations(range(s), 2):
            if Z[i] == Z[j]:
                mask &= V[i] != V[j]
        out = normalize(V[:, mask], p)
        if out is not None:
            yield out


def partition(z, n, s):
    # z 是已选的模 2n 代表，包括两个伙伴。
    L = len(z)
    if s == 5:
        yield (0, 0, 0, 1, 2, 3, 4)
        return

    def rec(j, values, M):
        if j == L:
            if len(values) == s:
                yield M
            return
        for k, a in enumerate(values):
            if z[j] % n == a:
                yield from rec(j + 1, values, M + (k,))
        if len(values) < s:
            yield from rec(j + 1, values + (z[j] % n,), M + (len(values),))

    yield from rec(2, (0,), (0, 0))


@lru_cache(None)
def orientations(signs):
    R = []
    for t in itertools.product(range(3), repeat=5):
        v = (0, 1) + t
        a = [sum((-1) ** h for h, r in zip(signs, v) if r == j) for j in range(3)]
        if a[0] != a[1] or a[1] != a[2]:
            continue
        # 合并 r→1−r 这一对称。它只将 c 与 c^{-1} 的根数互换。
        if t <= tuple((1 - r) % 3 for r in t):
            R.append(v)
    return R


def beta_vector(z, M, R, c, d, u):
    B = [{} for _ in range(1 + max(M))]
    for a, j, b in zip(z, M, R):
        e = (u * a) % d
        B[j][e] = (B[j].get(e, 0) + pow(c, b, 7)) % 7
    # 先作非零常量缩放，再排列非常数位置，供重复使用。
    factor = pow(next((a for m in B for a in m.values() if a), 1), -1, 7)
    V = [tuple(sorted(((factor * a) % 7, b) for b, a in z0.items() if a)) for z0 in B]
    perm = [0] + sorted(range(1, len(B)), key=lambda j: V[j])
    return tuple(V[j] for j in perm), perm


def solve_one(s, p, n, left, base, log=False):
    c0 = 2 * n
    while c0 % 7 == 0:
        c0 //= 7
    m0 = 2 * n // c0
    q = p * (2 * n)
    limit = (phi[q] - 3 * q // p + m0 - 1) // m0
    assert limit > 0
    D = {d: Field(p, d) for d in left}
    memo = {}
    entries = collections.Counter()
    maximum = 0
    a0 = 0
    for x in base:
        z = (0,) * (7 - len(x)) + tuple(x)
        for M in partition(z, n, s):
            Z = [z[M.index(i)] % n for i in range(s)]
            for R in orientations(tuple(j % 2 for j in z)):
                # 记录各个模 p 单位倍数类在全部核坐标中的贡献。
                nums = []
                for d, T in D.items():
                    for u in primitive_reps(d):
                        for c in (1, 2, 4):
                            B, perm = beta_vector(z, M, R, c, d, u)
                            key = (d, B)
                            if key not in memo:
                                memo[key] = solve(T, B)
                            act, Y = memo[key]
                            if Y is None:
                                continue
                            A = [perm[j] for j in act]
                            for v in expand_points(Y, A, s, p, Z):
                                nums.append((v, ord7(d)))
                a0 += 1
                if not nums:
                    continue
                positions = np.concatenate([v for v, t in nums])
                weights = np.repeat(
                    np.asarray([t for v, t in nums], dtype=np.int64),
                    [len(v) for v, t in nums],
                )
                index = np.argsort(positions)
                J = positions[index]
                starts = np.flatnonzero(np.r_[True, J[1:] != J[:-1]])
                counts = np.add.reduceat(weights[index], starts)
                maximum = max(maximum, int(counts.max(initial=0)))
                if maximum >= limit:
                    for y, w in zip(
                        J[starts][counts >= limit], counts[counts >= limit]
                    ):
                        entries[z, M, R, int(y)] = int(w)
                if log:
                    print(
                        "frame",
                        s,
                        q,
                        z,
                        M,
                        R,
                        len(J),
                        maximum,
                        limit,
                        len(entries),
                        flush=True,
                    )
    print(s, q, len(base), a0, len(memo), maximum, limit, len(entries), flush=True)
    return entries


def run(db, s, q, p, n, L, log=False):
    assert q == 2 * p * n
    base = base_for(s, q, n, db)
    rows = solve_one(s, p, n, L, base, log)
    return rows


if __name__ == "__main__":
    db = read(sys.argv[1])
    data = json.load(open(sys.argv[2]))
    out = []
    only = [int(t) for t in sys.argv[4:]]
    for s, q, k, *v in data:
        if k != "explicit" or only and q not in only:
            continue
        rows = run(db, s, q, *v)
        out.extend([s, q, *key, val] for key, val in rows.items())
    with open(sys.argv[3], "w") as f:
        json.dump(out, f)
