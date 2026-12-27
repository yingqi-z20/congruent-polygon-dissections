"""列出每列跨度至多四格时的所有转移，仅使用 Python 标准库。"""


def tilings(state, single=frozenset(), double=frozenset()):
    if not state:
        yield single, double
        return
    k = min(state)
    if k-1 not in single:
        yield from tilings(state-{k}, single | {k}, double)
    if k+1 in state:
        yield from tilings(state-{k, k+1}, single, double | {k})


def transitions(width):
    for code in range(1, 1 << width, 2):
        state = frozenset(j for j in range(width) if code >> j & 1)
        for a, b in tilings(state):
            other = b | a | {j-1 for j in a}
            if len(other) != 2*len(a)+len(b):
                continue
            m = min(other)
            if max(other)-m >= width:
                continue
            yield code, sum(1 << (j-m) for j in other), m


if __name__ == '__main__':
    pairs = list(transitions(5))
    for a,b,m in pairs:
        print(f"{a:2d} -> {b:2d}  {m:2d}")
    if [t for t in pairs if 7 in t[:2]] != [(7,7,-1), (7,7,0)]:
        raise ValueError
    graph = {}
    for a,b,m in pairs:
        if a != 7:
            graph.setdefault(a,[]).append((b, 2*m+1))
            graph.setdefault(b,[]).append((a,-2*m-1))
    height = {}
    for root in sorted(graph):
        if root in height:
            continue
        pending = [(root,0)]
        while pending:
            q,h = pending.pop()
            if q in height:
                if height[q] != h:
                    raise ValueError
                continue
            height[q] = h
            pending.extend((r,h+k) for r,k in graph[q])
    print('势函数',sorted(height.items()))
