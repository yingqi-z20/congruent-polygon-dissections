"""核对两对竖线上可能的字形。见相邻两列.md。"""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("请保留断言")

# 每个位置的两位，从低到高为正行和反行。
L = sum(v << (2*i) for i, v in enumerate((1, 1, 2, 1)))
R = sum(v << (2*i) for i, v in enumerate((2, 1, 2, 2)))
assert L & R and (L, R) == (101, 166)
START = (0, L, R)


def put(busy, recent, allowed):
    # 本列及之后三列尚有旧块。所选新块不得与之相撞。
    for t in START:
        if t & busy:
            continue
        a = busy | t
        if (a & 3) & ~allowed:
            continue
        left = allowed ^ (a & 3)
        if (recent | (recent >> 2) | (recent >> 4)) & left:
            continue
        yield (a >> 2, ((recent << 2) | left) & 63), (t, left)


def language():
    # 用一个小的非确定自动机表达第 1 列的两族字。
    edges = {}
    serial = 0

    def path(src, dst, labels):
        nonlocal serial
        for i, label in enumerate(labels):
            nxt = dst
            if i+1 < len(labels):
                serial += 1
                nxt = serial
            edges.setdefault((src, label), set()).add(nxt)
            src = nxt

    path("start", "end", [(0, 3)])
    # L 型。a 表示新块占 4 或 5 格，第一个位置若前一块为 5 格
    # （或没有前一块），则反行空一个位置。
    for src in ("start", "4", "5"):
        for a in (4, 5):
            path(src, str(a), [(L, 0 if src == "4" else 2), (R, 0),
                               (0, 0), (0, 0)] + [(0, 1)]*(a-4))
    # R 型。先一组 5 格，接若干组 5 格，再接 1 格。
    for src in ("start", "r"):
        path(src, "r", [(R, 1 if src == "start" else 0), (0, 2),
                        (L, 0), (0, 0), (0, 1)])
    path("r", "end", [(0, 2)])

    # 检查从左端到右端的每个可行词均被上面的自动机接收。
    todo = [((0, 0), frozenset(["start"]))]
    seen = set()
    while todo:
        state, possible = todo.pop()
        if (state, possible) in seen:
            continue
        seen.add((state, possible))
        if state[0] == 0:
            assert possible & {"start", "end", "5"}
        for nxt, label in put(*state, 3):
            pos = frozenset(u for v in possible for u in edges.get((v, label), ()))
            todo.append((nxt, pos))
    print("first strip, product states", len(seen))


# 接近平面内部的局部字。编号 4、5 表示 L 型的两种块，6 为 R 型。
def following(s):
    n, k = s
    if n == 6:
        return [(6, (k+1) % 5)]
    if k+1 == n:
        return [(4, 0), (5, 0)]
    return [(n, k+1)]


def f(t):
    return int(t in ((5, 4), (6, 2)))


def g(t):
    return int(t[1] == 0)


def free(t):
    return int(t in ((5, 2), (6, 3), (4, 1), (4, 2), (4, 3)))


def windows():
    S = [(n, k) for n in (4, 5, 6) for k in range(min(n, 5))]
    before = {t: [v for v in S if t in following(v)] for t in S}
    triples = [(a, b, c) for a in S for b in following(a) for c in following(b)]
    # 直接核对未算镜像时的剩余量。
    for a, b, c in triples:
        for d in following(c):
            assert free(a) == 1-g(a)-f(a)-f(b)-f(d)
    for p, q in product(triples, repeat=2):
        x, y = free(p[0])-f(q[2]), free(q[0])-f(p[2])
        if min(x, y) < 0:
            continue
        steps = [(p[1:]+(u,), (v,)+q[:2])
                 for u in following(p[2]) for v in before[q[0]]]
        yield (p, q), (x + 2*y, steps)


def second():
    contexts = dict(windows())
    old = {0}
    for _ in range(3):
        old = {(b | t) >> 2 for b in old for t in START if not b & t}
    print("second strip, contexts and incoming masks", len(contexts), len(old))

    def step(state):
        w, b, a = state
        allowed, steps = contexts[w]
        for (new_b, new_a), _ in put(b, a, allowed):
            for v in steps:
                if v in contexts:
                    yield v, new_b, new_a

    # 左端放宽近三格的单点限制，旧块仍须来自前三格。
    S = {(w, b, 0) for w in contexts for b in old}
    for _ in range(14):
        S = {y for x in S for y in step(x)}
    assert len(S) == 101 and {y for x in S for y in step(x)} == S
    # 再要求能前进 7 步。
    for _ in range(7):
        S = {x for x in S if any(y in S for y in step(x))}
    assert len(S) == 23
    nxt = {x: [y for y in step(x) if y in S] for x in S}
    assert all(len(v) == 1 for v in nxt.values())
    assert set(v[0] for v in nxt.values()) == S
    print("states after left and right restrictions", 101, len(S))

    # 按正行的状态序列划分三个周期，每个周期同时检查反行的相位。
    cycle = Counter()
    words = set()
    for x in S:
        p, q = [], []
        z = x
        while True:
            (u, v), _, _ = z
            p.append(u[0])
            q.append(v[0])
            z = nxt[z][0]
            if z == x:
                break
        length = len(p)
        if 6 in {t[0] for t in p}:
            kind, pattern, delta = "R5", [(6, i) for i in range(5)], 3
        elif length == 5:
            kind, pattern, delta = "L5", [(5, i) for i in range(5)], 4
        else:
            kind, pattern, delta = "L13", [(n, i) for n in (4, 5, 4) for i in range(n)], 3
        assert len(pattern) == length
        shifts = {tuple(pattern[i:]+pattern[:i]) for i in range(length)}
        assert tuple(p) in shifts and tuple(reversed(q)) in shifts
        assert all(g(p[i]) == g(q[(i+delta) % length]) for i in range(length))
        cycle[kind] += 1
        words.add(tuple((g(p[i % length]), f(p[i % length])) for i in range(-10, 11)))
    assert cycle == {"L5": 5, "R5": 5, "L13": 13}
    assert len(words) == 23
    print("cycles", sorted(cycle.items()))


if __name__ == "__main__":
    language()
    second()
