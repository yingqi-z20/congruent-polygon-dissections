"""正八边形折带的角点排除。证明见 octagon-grid.zh.md。
只用标准库。所有位置、匹配和排斥检查均在四维整数格进行。
"""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product


def step(v, i, d=1):
    return v[:i] + (v[i] + d,) + v[i+1:]


def move(v, b):
    return tuple(a + x for a, x in zip(v, b))


def difference(v, b):
    return tuple(a - x for a, x in zip(v, b))


def reverse(edge):
    i, v, d = edge
    return i, v, -d


def orientations(word):
    """路径可以反向阅读，翻面时还要互换 1 和 3。"""
    return sorted({tuple(4-j if flip else j for j in word[::r])
                   for flip in (False, True) for r in (1, -1)})


def template(i, word):
    """(i,v,d) 表示从 v 到 v+e_i 的单位边，d 是行走的正负号。"""
    v = (0, 0, 0, 0)
    edges, faces = [(i, v, 1)], []
    for c in word:
        j = (i+c) % 4
        d = 1 if i < j else -1
        u = step(v, j, d)
        a = min(u, v)
        edges.extend([(j, a, -d), (j, step(a, i), d)])
        faces.append((min(i, j), max(i, j), a))
        v = u
    edges.append((i, v, -1))
    return edges, faces


def corner_possible(word, radius):
    """只检查坐标和小于 radius 的基点处的边。返回可否延续及调用数。"""
    front = {(i, step((0, 0, 0, 0), i, h), d)
             for i, d in ((0, 1), (3, -1)) for h in range(radius)}
    forbidden = frozenset(map(reverse, front))
    tiles, support = [], defaultdict(list)
    for i, w in product(range(4), orientations(word)):
        edges, faces = template(i, w)
        for j, v, d in edges:
            support[j, d].append((len(tiles), v))
        tiles.append((edges, faces))

    @lru_cache(None)
    def placements(edge):
        j, v, d = edge
        result = []
        for t, w in support[j, d]:
            b = difference(v, w)
            edges, faces = tiles[t]
            cells, boundary = set(), set()
            for i, k, z in faces:
                u = move(z, b)
                if min(u) < 0:
                    break
                cells.add(("面", i, k, u[i], u[k]))
                # 截线上的步序减去常数 jM。负向走的一步从坐标较大处出发。
                for j, other in ((i, k), (k, i)):
                    rank = sum(u[j+1:]) - sum(u[:j]) - (other < j)
                    cells.add(("步", j, u[j], rank))
            else:
                for i, z, sign in edges:
                    u = move(z, b)
                    if sum(u) < radius:
                        boundary.add((i, u, sign))
                if forbidden.isdisjoint(boundary):
                    result.append((cells, boundary))
        return result

    calls = 0

    def search(needed, occupied, used):
        nonlocal calls
        calls += 1
        if not needed:
            return True
        # 最少候选优先。排序只用来固定搜索顺序。
        choice = None
        for e in sorted(needed):
            available = [(cells, edges) for cells, edges in placements(e)
                         if occupied.isdisjoint(cells) and used.isdisjoint(edges)]
            if not available:
                return False
            if choice is None or len(available) < len(choice):
                choice = available
        for cells, edges in choice:
            more = (needed - edges) | {reverse(e) for e in edges - needed}
            if search(more, occupied | cells, used | edges):
                return True
        return False

    result = search(front, set(), set())
    return result, calls


def main():
    # 已知可以铺正八边形的折带，作正对照。
    if not corner_possible((1, 2, 3), 6)[0]:
        raise ValueError("正对照未通过")
    words = sorted({min(w, w[::-1]) for w in permutations((1, 1, 1, 2, 2, 3))})
    if len(words) != 30:
        raise ValueError("路径数量不符")
    counts = []
    for w in words:
        possible, calls = corner_possible(w, 6)
        if possible:
            raise ValueError(f"仍有角点候选 {w}")
        counts.append(calls)
    print(f"排除 {len(words)} 种路径，共 {sum(counts)} 次递归调用，单种最多 {max(counts)} 次。")


if __name__ == '__main__':
    main()
