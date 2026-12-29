"""反向读取第一列，求第二列重叠区域的全部可能前缀。见上端四项.md。"""
from ladder import following, free, put

positions = [(n, k) for n in (4, 5) for k in range(n)]
before = {t: [v for v in positions if t in following(v)] for t in positions}


def prefix():
    # 重叠开始前，反行完全在第一列的区间外。
    seen = set()
    active = {((4, 0), 0, 0), ((5, 0), 0, 0)}
    while active:
        seen |= active
        active = {
            (r, nb, na)
            for t, b, a in active
            for (nb, na), _ in put(b, a, free(t)+2*(t != (5, 2)))
            for r in following(t)
        } - seen
    return seen


def step(state):
    t, u, b, a = state
    lo = free(t)-(u == (5, 2))
    hi = free(u)-(t == (5, 2))
    if min(lo, hi) < 0:
        return
    for (nb, na), _ in put(b, a, lo+2*hi):
        for r in following(t):
            for s in before[u]:
                yield r, s, nb, na


def check():
    init = prefix()
    assert len(init) == 31
    start = {(t, (5, 4), b, a) for t, b, a in init}
    edges = {}
    todo = list(start)
    while todo:
        x = todo.pop()
        if x not in edges:
            edges[x] = set(step(x))
            todo.extend(edges[x])
    active = set(edges)
    counts = [len(active)]
    for _ in range(9):
        active = {x for x in active if active & edges[x]}
        counts.append(len(active))
    assert counts == [100, 46, 27, 19, 12, 9, 8, 7, 6, 5]
    assert {x[:2] for x in active} == {((5, k), (5, 4-k)) for k in range(5)}
    assert len(active & start) == 1
    for x in active:
        y, = active & edges[x]
        assert y[0] == (5, (x[0][1]+1) % 5)
    print("前缀可达状态", len(init), "重叠区向右至少延伸 0 到 9 步时", counts)


if __name__ == "__main__":
    check()
