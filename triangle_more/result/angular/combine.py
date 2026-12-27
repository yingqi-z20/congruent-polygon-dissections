"""合并较小循环商的表。"""

from profiles import *


def partial(s, n, db):
    Q = validq(s, n)
    out = {}
    for d in sorted(divs(n), reverse=True):
        if d == n or (s, d) not in db:
            continue
        V = db[s, d]
        # 包含 n 的群阶中只需有一个满足必要条件。
        good = {x: t for x, t in V.items() if any(passes(s, q, d, t) for q in Q)}
        if not good:
            return {d: {}}
        out[d] = good
    return out


def paircost(i, X, j, Y):
    g = math.gcd(i, j)
    c = 0
    for y in Y:
        A = {
            tuple(sorted(a * t % (2 * j) for t in y))
            for a in ((1,) if g == 1 else units(2 * j))
        }
        b = math.factorial(len(y)) // math.prod(
            math.factorial(k) for k in collections.Counter(y).values()
        )
        c += len(A) * b
    return len(X) * c


def join(s, i, X, j, Y):
    g = math.gcd(i, j)
    n = i * j // g
    inv = pow(i // g, -1, j // g)
    # 互素时，两个表的单位变换由中国剩余定理合并。其他情况给第二个表允许全部单位变换。
    L = collections.defaultdict(set)
    for y in Y:
        for z in {
            tuple(sorted(a * b % (2 * j) for b in y))
            for a in ((1,) if g == 1 else units(2 * j))
        }:
            for t in set(itertools.permutations(z)):
                L[tuple(b % (2 * g) for b in t)].add(t)
    for x in X:
        for y in L[tuple(b % (2 * g) for b in x)]:
            z = tuple(
                a + 2 * i * ((b - a) // (2 * g) * inv % (j // g)) for a, b in zip(x, y)
            )
            if len({0} | {v % n for v in z}) > s:
                continue
            if not divisors_check(z, 2 * n):
                continue
            yield z, None


def extend(s, n, db, cap=10**9):
    B = partial(s, n, db)
    if any(not v for v in B.values()):
        return 0, {}
    choices = [(cost_lift(n, m, L), m, 0) for m, L in B.items()]
    for i, X in B.items():
        for j, Y in B.items():
            if i != j and math.lcm(i, j) == n:
                choices.append((paircost(i, X, j, Y), i, j))
    b, i, j = min(choices)
    if b > cap:
        return b, None
    gen = join(s, i, B[i], j, B[j]) if j else lift(n, s, i, B[i])
    d = {}
    for x, _ in gen:
        t = sig(x, n, maxrad(s, n))
        if t and any(passes(s, q, n, t) for q in validq(s, n)):
            d[canonical(x, 2 * n)] = t
    return b, d


if __name__ == "__main__":
    db = read(sys.argv[1])
    lim = int(sys.argv[3])
    cap = int(sys.argv[4])
    for s in (3, 4, 5):
        for n in range(48, lim + 1):
            if not validq(s, n) or (s, n) in db:
                continue
            if any(p > 47 and phi[p] == p - 1 for p in divs(n)):
                continue
            start = time.perf_counter()
            b, d = extend(s, n, db, cap)
            print(
                s,
                n,
                b,
                len(d) if d is not None else -1,
                round(time.perf_counter() - start, 2),
                flush=True,
            )
            if d is not None:
                db[s, n] = d
    save(db, sys.argv[2])
