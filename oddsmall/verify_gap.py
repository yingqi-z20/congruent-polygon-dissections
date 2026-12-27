"""定理 23。三维齐次有理坐标的角度分支与两个有限有向图。Python 3.10+。"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import gcd

if not __debug__:
    raise RuntimeError("请启用断言")


# 点 (x,y,g,h) 的仿射坐标为 (x/h,y/h,g/h)，h>0。
# 平面 (a,b,c,d) 的保留侧为 ax+by+cg+dh >= 0。
def dot(p, r):
    x, y, g, h = p
    a, b, c, d = r
    return x*a+y*b+g*c+h*d


def neg(r):
    return tuple(-a for a in r)


def hom(*v):
    d = gcd(*v)
    assert d > 0
    return tuple(x//d for x in v)


def independent(P, Q):
    a, b, c, _ = P
    x, y, z, _ = Q
    return a*y != b*x or b*z != c*y or c*x != a*z


STRICT = ((1, 0, 0, 0), (-2, 1, 0, 0), (1, -2, 0, 1),
          (0, 0, 1, 0), (0, 0, -1, 2))


def initial():
    V = [(0, 0, 1), (0, 1, 2), (1, 2, 3)]
    return tuple(sorted((x, y, g*h, h) for x, y, h in V for g in (0, 2))), STRICT


def clip(B, r):
    """以一个闭半空间裁剪，保留恰落在切面上的边和点。"""
    V, C = B
    vals = [(p, dot(p, r)) for p in V]
    if all(t >= 0 for p, t in vals):
        return B
    if all(t < 0 for p, t in vals):
        return None
    out = {p for p, t in vals if t >= 0}
    for p, u in vals:
        if u <= 0:
            continue
        for q, v in vals:
            if v >= 0:
                continue
            planes = [s for s in C if not dot(p, s) and not dot(q, s)]
            if any(independent(s, t) for s, t in combinations(planes, 2)):
                out.add(hom(*(u*y-v*x for x, y in zip(p, q))))
    assert out
    assert all(p[3] > 0 and all(dot(p, s) >= 0 for s in (*C, r)) for p in out)
    if any(all(not dot(p, s) for p in out) for s in STRICT):
        return None
    return tuple(sorted(out)), tuple(s for s in (*C, r) if any(not dot(p, s) for p in out))


def slab(B, r, s):
    C = clip(B, r)
    return clip(C, s) if C else None


def allowed(B, v):
    """已占标签 v 的角度不得落入根附近的开弧，重合于根这一种情形单独保留。"""
    i, j = v
    lo = min((i*x+j*y)//d for x, y, g, d in B[0])
    hi = max((i*x+j*y)//d for x, y, g, d in B[0])
    for k in range(lo, hi+1):
        C = slab(B, (7*i, 7*j, -1, -7*k), (-7*i, -7*j, 1, 7*k+5))
        if C:
            yield C
        r = (i, j, 0, -k)
        C = slab(B, r, neg(r))
        if C:
            yield C


@cache
def projection(V):
    """返回投影的射影直线，或平面、孤立点。已由整除条件或定理 20 排除则返回 None。"""
    x, y, _, h = V[0]
    for x1, y1, _, h1 in V[1:]:
        if x1*h == x*h1 and y1*h == y*h1:
            continue
        a, b, c = hom(y*h1-h*y1, h*x1-x*h1, x*y1-y*x1)
        if any(a*xi+b*yi+c*hi for xi, yi, _, hi in V):
            return "plane"
        if (a-b) % 3:
            return None
        if a > 0 or (a == 0 and b > 0):
            return a, b, c
        return -a, -b, -c
    a, b, h = hom(x, y, h)
    if h % 3 or (a*b*(a-b)) % 3 == 0 or h <= 42 or h == 48:
        return None
    return "point"


def weight(v):
    return max(abs(v[0]), abs(v[1]), abs(v[0]+v[1]))


def column(a, b, s):
    return (a+s, b, s), (a, b+s, s), (a, b, s)


def options(r):
    a, b, s = r
    return column(a-s, b, s), column(a, b-s, s), column(a, b, s)


def angular_search():
    # 未覆盖而必须覆盖的行称为 pending。每个标签有正负两行。
    results = Counter()
    calls = 0

    def visit(used, pending, B):
        nonlocal calls
        kind = projection(B[0])
        if kind is None:
            return
        calls += 1
        if not pending:
            results[kind] += 1
            return
        best = None
        for r in sorted(pending, key=lambda t: (weight(t), t)):
            feasible = [z for z in options(r) if not used.intersection(z)]
            if not feasible:
                return
            if best is None or len(feasible) < len(best):
                best = feasible
                if len(best) == 1:
                    break
        for z in best:
            cells = [B]
            left = pending.copy()
            for a, b, s in z:
                if (a, b, s) in left:
                    left.remove((a, b, s))
                    continue
                if (a, b, -s) in used:
                    continue
                if weight((a, b)) <= 10:
                    left.add((a, b, -s))
                cells = [C for cell in cells for C in allowed(cell, (a, b))]
                if not cells:
                    break
            for C in cells:
                visit(used.union(z), left, C)

    visit(set(), {(0, 0, 1), (0, 0, -1)}, initial())
    assert "plane" not in results and "point" not in results
    for a, b, c in results:
        assert (a, b) in [(0, 3), (2, 2), (3, 3), (2, -4), (3, -6), (6, -3)]
        assert gcd(a, b) in (2, 3) and gcd(a, b, c) == 1
    print("nodes", calls, "leaves", sum(results.values()))
    for line, count in sorted(results.items()):
        print(line, count)


# 有限有向图部分。R 将二值串循环移位，最低位为角度组的第零个位置。
def R(v, d):
    return ((v << 1) | (v >> (d-1))) & ((1 << d)-1)


def row_graph(d):
    alphabet = range(1 << d)
    plus = defaultdict(list)
    minus = defaultdict(list)
    for p in alphabet:
        for q in alphabet:
            if p & q:
                continue
            for r in alphabet:
                if (p | q) & r:
                    continue
                L = p | q | r
                inv = (r >> 1) | ((r & 1) << (d-1))
                plus[L].append((p, q, inv))
                minus[L].append((R(r, d), q, p))
    graph = defaultdict(list)
    for L in plus:
        for a, b, c in plus[L]:
            for x, y, z in minus[L]:
                graph[a, x, b, y].append((b, y, c, z))
    return graph


def cyclic_classes(graph):
    # 可互达类直接由正、逆两个方向的可达集合求交。
    reverse = defaultdict(list)
    for a, row in graph.items():
        for b in row:
            reverse[b].append(a)

    def reachable(G, start):
        seen = {start}
        q = [start]
        for v in q:
            for w in G.get(v, ()):
                if w not in seen:
                    seen.add(w)
                    q.append(w)
        return seen

    todo = set(graph)
    while todo:
        v = min(todo)
        C = reachable(graph, v) & reachable(reverse, v)
        todo -= C
        if len(C) > 1 or v in graph[v]:
            yield C


def check_graph(d):
    graph = row_graph(d)
    data = Counter()
    for C in cyclic_classes(graph):
        edges = {v: [w for w in graph[v] if w in C] for v in C}
        if all(v[0] in (0, (1 << d)-1) for v in C):
            data["constant", len(C)] += 1
        elif all(len(row) == 1 for row in edges.values()):
            assert len(C) <= 9
            data["cycle", len(C)] += 1
        else:
            assert d == 3
            queue = [min(C)]
            phase = {queue[0]: 0}
            for v in queue:
                for w in edges[v]:
                    if w not in phase:
                        phase[w] = (phase[v]+1) % 3
                        queue.append(w)
                    assert phase[w] == (phase[v]+1) % 3
            assert len(phase) == len(C)
            for v in C:
                w = tuple(R(x, d) for x in v)
                assert w in C and phase[w] == (phase[v]+1) % 3
            data["phase", len(C)] += 1
    print("order", d, sorted(data.items()))


if __name__ == "__main__":
    angular_search()
    for d in (2, 3):
        check_graph(d)
