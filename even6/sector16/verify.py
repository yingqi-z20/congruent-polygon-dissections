"""核查正十边形十六分扇区模型中的有限表，仅使用 Python 标准库。"""
from fractions import Fraction
from itertools import combinations, product


# 每个有序对依次是该扇区向左和向右的动作数。
TABLE = [
    (1, ((0, 0), (2, 2), (3, 1), (1, 3), (2, 2))),
    (2, ((0, 2), (0, 2), (2, 0), (2, 0), (4, 4))),
    (2, ((0, 2), (1, 1), (2, 0), (3, 2), (2, 3))),
    (2, ((0, 2), (0, 2), (2, 3), (0, 2), (1, 4))),
    (2, ((1, 1), (1, 1), (3, 2), (1, 1), (2, 3))),
]


def canonical(graph):
    reverse = tuple((r, l) for l, r in reversed(graph))
    return min(g[i:] + g[:i] for g in (graph, reverse) for i in range(5))


def all_graphs():
    # 出度 o 和入度 q 满足 a o + (5-a) q = 16，且不可能 o=q。
    choices = list(product(range(17), repeat=2))
    areas = {Fraction(16 - 5*q, o-q) for o, q in choices if o != q}
    for a in areas:
        if not 0 < 2*a <= 5:
            continue
        degrees = [(o, q) for o, q in choices if a*o + (5-a)*q == 16]
        for deg in product(degrees, repeat=5):
            if sum(o for o, q in deg) != 16 or sum(q for o, q in deg) != 16:
                continue
            for right in product(*(range(o+1) for o, q in deg)):
                left = [deg[i][0]-right[i] for i in range(5)]
                if all(left[(i+1) % 5] + right[i-1] == deg[i][1] for i in range(5)):
                    yield a, canonical(tuple(zip(left, right)))


def directions(graph):
    """第 i 对半径上，左列表示 e=+1 的动作，右列表示 e=-1。"""
    return [(graph[i][0], graph[i-1][1]) for i in range(5)]


def special_actions(graph):
    """表中 III 的剩余平移量。每个动作按 (j,e,s) 记。"""
    opts = []
    for i, (left, right) in enumerate(directions(graph)):
        pairs = []
        if left + right == 3:
            for j in (i, i+5):
                pairs.append([(j, 0), (j, 3), ((j+5) % 10, 2)])
        else:
            assert (left, right) == (2, 2)
            pairs.append([(i, 0), (i+5, 0), (i, 1), (i+5, 1)])
        options = []
        for positions in pairs:
            for neg in combinations(range(left+right), right):
                options.append([(j, -1 if k in neg else 1, s)
                                for k, (j, s) in enumerate(positions)])
        opts.append(options)
    for pieces in product(*opts):
        yield sum(pieces, [])


def matrix(actions):
    # 列依次为 A 正、B 正、A 负、B 负和常数列。对应积分见正文。
    M = [[0, 0, 0, 0, 1] for _ in range(10)]
    for j, e, s in actions:
        for col, (sigma, tau) in enumerate(((1, 1), (1, -1), (-1, 1), (-1, -1))):
            i = (j + 5*(sigma == -1) - (e*tau == -1)) % 10
            M[i][col] += 2**(s if sigma == 1 else 3-s)
    return M


def rank_mod_101(M):
    basis = {}
    for row in M:
        row = [x % 101 for x in row]
        while any(row):
            k = next(i for i, x in enumerate(row) if x)
            if k not in basis:
                inv = pow(row[k], 99, 101)
                basis[k] = [x*inv % 101 for x in row]
                break
            row = [(x-row[k]*y) % 101 for x, y in zip(row, basis[k])]
    return len(basis)


def main():
    if not __debug__:
        raise RuntimeError("请用正常模式运行，不能关掉 assert。")
    assert set(all_graphs()) == set(TABLE)
    print("面积图恰有 5 种")
    for name, (a, graph) in zip(('I', 'II', 'III', 'IV', 'V'), TABLE):
        print(name, 'a =', a, '各对半径的方向计数', directions(graph))
    count = 0
    for actions in special_actions(TABLE[2][1]):
        assert len(actions) == len(set(actions)) == 16
        assert [sum(s == i for _, _, s in actions) for i in range(4)] == [6, 2, 4, 4]
        assert rank_mod_101(matrix(actions)) == 5
        count += 1
    assert count == 864
    print("剩余 864 个动作表的增广矩阵模 101 均有秩 5")


if __name__ == '__main__':
    main()
