"""从指定的三组 16 个保留格开始，搜索菱形对。只向标准输出写证书。"""

from collections import Counter, defaultdict
from itertools import combinations

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from check import N, GAP, DIR, shift, rotate


def rotations(p):
    return p, rotate(p), rotate(rotate(p))


def reserved():
    # 一组三角形在三个方向上都允许步长为 4 的匹配。
    y_ranges = [(12, 16), (4, 16), (0, 12), (0, 12), (4, 8)]
    return {
        p
        for i, (a, b) in enumerate(y_ranges)
        for j in range(a, b + 1, GAP)
        for p in rotations((2 + GAP * i, j, 0))
    }


def candidates(cells):
    """枚举同一个菱形对的三次旋转。十二个三角形合在一起选用。"""
    seen = set()
    for i, j, e in cells:
        if e:
            continue
        u = (i, j, 0)
        for delta, axes in [((0, 0), (0, 1)), ((1, 0), (0, 2)), ((0, 1), (1, 2))]:
            v = (i - delta[0], j - delta[1], 1)
            for a in axes:
                tile = (u, v, shift(u, DIR[a]), shift(v, DIR[a]))
                copies = list(zip(*(rotations(z) for z in tile)))
                key = frozenset(z for t in copies for z in t)
                if len(key) != 12 or not key <= cells.keys() or key in seen:
                    continue
                seen.add(key)
                yield copies


def solve():
    holes = reserved()
    assert len(holes) == N
    cells = {
        (x, y, s): min(rotations((x, y, s)))
        for s in (0, 1)
        for x in range(N - s)
        for y in range(N - s - x)
        if (x, y, s) not in holes
    }
    covering = {p: [] for p in cells.values()}
    crosses = defaultdict(list)
    pool = IDPool()
    labels = {}
    for copies in candidates(cells):
        index = pool.id()
        for p in copies[0]:
            covering[cells[p]].append(index)
        for u, v, w, z in copies:
            if u[0] != v[0]:
                assert abs(u[0] - w[0]) == GAP
                crosses[min(u[0], w[0])].append(index)
            if u[1] == w[1]:
                i = min(u[0], w[0])
                labels[index] = (u[1], i, "A" if u[0] == v[0] else "B")
    with Solver(name="cadical300") as sat:
        for options in covering.values():
            sat.add_clause(options)
            for a, b in combinations(options, 2):
                sat.add_clause([-a, -b])
        # 根据保留格分布，逐条确定跨越直线 x=r、x=r+4 的菱形对数。
        counts = Counter(x for x, y, s in holes)
        starts = [0] * N
        total = 0
        for r in range(1, N):
            total += counts[r - 1] - 1
            starts[r] = total - (starts[r - GAP] if r >= GAP else 0)
            options = crosses[r]
            assert 0 <= starts[r] <= len(options)
            if starts[r] == 0:
                for a in options:
                    sat.add_clause([-a])
            else:
                sat.append_formula(CardEnc.equals(options, starts[r], vpool=pool))
        if not sat.solve():
            raise RuntimeError("无解")
        yield from sorted(labels[a] for a in sat.get_model() if a in labels)


if __name__ == "__main__":
    rows = defaultdict(list)
    for j, i, tag in solve():
        rows[j].append(f"{tag}{i}")
    for j, items in rows.items():
        print(j, *items)
