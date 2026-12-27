"""枚举《八边形四朝向》短乘积引理中的系数层。只用 Python 标准库。"""
from itertools import combinations_with_replacement, product


def tables(n):
    """n 的有序正整数拆分。"""
    if n == 0:
        yield ()
        return
    for j in range(1, n + 1):
        for tail in tables(n - j):
            yield (j,) + tail


def options(a, b, used):
    """已取完每行的前 used[i] 格，逐一列出下一层可能选择的格子。"""
    corners = [(i, j) for i, j in enumerate(used)
               if j < len(b) and (i == 0 or j < used[i-1])]
    for bits in range(1 << len(corners)):
        cells = tuple(cell for k, cell in enumerate(corners) if bits >> k & 1)
        new = list(used)
        weight = 0
        for i, j in cells:
            new[i] += 1
            weight += a[i] * b[j]
        yield tuple(new), weight, cells


def layers(p, a, b, c, d, u, v):
    if u[-1] == len(b) and v[-1] == len(d):
        yield ()
        return
    for (x, i, left), (y, j, right) in product(options(a, b, u), options(c, d, v)):
        if i + j == 0 or (i - j) % p != 0:
            continue
        for tail in layers(p, a, b, c, d, x, y):
            yield ((left, right),) + tail


def candidates(p, r):
    ans = set()
    for a, b in combinations_with_replacement(tables(r), 2):
        if len(a) + len(b) == 2:
            continue
        # 同时反转两边的指数，只取左边字典序较小的一种。
        if (a, b) > tuple(sorted((a[::-1], b[::-1]))):
            continue
        for c, d in combinations_with_replacement(tables(p-r), 2):
            # 首、尾两层必各自相遇，因为各单个和的端点系数非零。
            if len(c) + len(d) == 2:
                continue
            if (a[0]*b[0] - c[0]*d[0]) % p or (a[-1]*b[-1] - c[-1]*d[-1]) % p:
                continue
            for order in layers(p, a, b, c, d, (0,)*len(a), (0,)*len(c)):
                # C、D 次数表相同时可对调两者。
                if c == d:
                    switched = tuple((x, tuple(sorted((j, i) for i, j in y))) for x, y in order)
                    order = min(order, switched)
                ans.add((a, b, c, d, order))
    return ans


def code(seq):
    return ''.join(map(str, seq))


if __name__ == '__main__':
    expected = {(5, 2): ['11 2 12 21'],
                (7, 2): ['11 2 131 212'],
                (7, 3): ['111 12 13 13', '111 3 13 31', '12 12 211 4']}
    for (p, r), goal in expected.items():
        found = []
        for a, b, c, d, order in sorted(candidates(p, r)):
            name = ' '.join(map(code, (a, b, c, d)))
            found.append(name)
            print(f'p={p}, r={r}, {name}')
            for left, right in order:
                i = sum(a[x]*b[y] for x, y in left)
                j = sum(c[x]*d[y] for x, y in right)
                print(f'  ({i},{j})  {left}  {right}')
        assert sorted(found) == sorted(goal)
    print('五行次数表及各自的指数次序核对通过。')
