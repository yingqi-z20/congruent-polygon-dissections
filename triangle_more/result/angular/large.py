"""大素因子对应的傅里叶列独立性与核维数上界。"""

from profiles import *
from flint import fq_default_ctx, fq_default_poly_ctx, nmod_poly


@lru_cache(None)
def ord7(n):
    if n == 1:
        return 1
    assert n % 7
    return next(j for j in divs(phi[n]) if pow(7, j, n) == 1)


@lru_cache(None)
def orbit(p, g):
    return {pow(7, k, p) for k in range(0, ord7(p), g)}


def cube(H, p, s):
    if len(H) < s:
        return False
    if s == 2:
        return True
    H = sorted(H)
    T = collections.defaultdict(list)
    for i, x in enumerate(H):
        for y in H[:i]:
            d = x - y
            if d > p // 2:
                d = p - d
                z = y
            else:
                z = x
            T[d].append(z)
    return any(cube(V, p, s - 1) for V in T.values() if len(V) >= s - 1)


@lru_cache(None)
def delta(p, g, s):
    H = orbit(p, g)
    # 利用等差数列加速。这里只在 H 是乘法群时使用。
    if any(all((1 + i * (x - 1)) % p in H for i in range(2, s)) for x in H if x != 1):
        return True
    return cube(H, p, s)


@lru_cache(None)
def rank4(p, g):
    if delta(p, g, 4):
        return True
    h = ord7(p) // g
    if h < 4:
        return False
    K0 = fq_default_ctx(7, g)
    R = fq_default_poly_ctx(K0)
    X = R.gen()
    factor = next(f for f, e in nmod_poly([1] * p, 7).factor()[1])
    f = next(f for f, e in R([int(z) for z in factor]).factor()[1])
    assert f.degree() == h and f.is_irreducible() and pow(X, p, f) == 1 and X % f != 1
    V = []
    a = R(1)
    for i in range(p):
        V.append([a[j] for j in range(1, h)])
        a = a * X % f
    U = orbit(p, g)
    S = set()
    for i in range(1, p):
        if i in S:
            continue
        S.update(i * u % p for u in U)
        v = V[i]
        l = next(j for j, c in enumerate(v) if not c.is_zero())
        u = v[l].inverse()
        E = collections.defaultdict(list)
        for j in range(1, p):
            if i == j:
                continue
            w = V[j]
            c = w[l] * u
            t = [a - b * c for a, b in zip(w, v)]
            j0 = next((k for k, z in enumerate(t) if not z.is_zero()), -1)
            if j0 < 0:
                return False
            u0 = t[j0].inverse()
            # 成比例的向量有相同的首个非零位置及归一化前缀。
            # 只有前缀重复时才需用全向量作精确比较。
            key = (j0, tuple(tuple((z * u0).to_list()) for z in t[j0 + 1 : j0 + 5]))
            for prior in E[key]:
                if all(t[j0] * a == prior[j0] * b for a, b in zip(prior, t)):
                    return False
            E[key].append(t)
    return True


def viable(db, s):
    for q in candidates(s):
        n = q // 2
        test = {}
        for m in sorted(divs(n), reverse=True):
            if (s, m) not in db:
                continue
            good = [x for x, sg in db[s, m].items() if passes(s, q, m, sg)]
            if not good:
                break
            test[m] = good
        else:
            yield q, test


def base_for(s, q, n, db):
    if (s, n) in db:
        return [x for x, sg in db[s, n].items() if passes(s, q, n, sg)]
    from combine import join

    for i in divs(n):
        j = n // i
        if (s, i) not in db or (s, j) not in db or math.gcd(i, j) > 1:
            continue
        X = base_for(s, q, i, db)
        Y = base_for(s, q, j, db)
        out = set()
        for x, _ in join(s, i, X, j, Y):
            t = sig(x, n, maxrad(s, n))
            if t and passes(s, q, n, t):
                out.add(canonical(x, 2 * n))
        return sorted(out)
    raise AssertionError((s, q, n))


def candidate(s, q):
    p = max(d for d in divs(q) if phi[d] == d - 1)
    if p <= 47:
        return ("small",)
    assert (q // p) % p
    n = q // (2 * p)
    C = 2 * n
    while C % 7 == 0:
        C //= 7
    group = math.gcd(ord7(p), ord7(C))
    left = [d for d in divs(C) if not delta(p, math.gcd(ord7(p), ord7(d)), s)]
    if 3 * (C + (p - 1) * sum(phi[d] for d in left)) * (2 * n // C) < phi[q]:
        return ("differences",)
    # 小素数且 n=1 时留待直接枚举。
    if s == 5 and n == 1 and p <= 625:
        return ("explicit", p, n, left)
    if rank4(p, group):
        if s <= 4:
            assert 3 * q // p < phi[q]
            return ("rank4",)
        if n > 1:
            assert p - 1 + 3 * q // p < phi[q]
            return ("unique",)
        if ord7(p) > 5:
            assert p > 625
            return ("cover",)
    return ("explicit", p, n, left)


if __name__ == "__main__":
    db = read(sys.argv[1])
    B = {}
    for s in (3, 4, 5):
        L = collections.Counter()
        for q, test in viable(db, s):
            z = candidate(s, q)
            B[s, q] = z
            L[z[0]] += 1
            if z[0] in ("small", "explicit"):
                print(s, q, *z, flush=True)
        print(s, L, flush=True)
    with open(sys.argv[2], "w") as f:
        json.dump([[s, q, *v] for (s, q), v in sorted(B.items())], f)
