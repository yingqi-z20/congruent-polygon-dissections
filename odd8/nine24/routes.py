"""正九边形 24 等分中的折回路，整数核验。"""

from pathlib import Path
from verify import (ZERO, ONE, V, C, DIRECTIONS, root, rot, bar,
                    sign, add, mul, sub)


def times(x, y):
    value = ZERO
    for j, a in enumerate(x):
        value = add(value, mul(a, rot(j, y)))
    return value


def square(x):
    return times(x, bar(x))


def walk(indices):
    # 端点起于第零源层，偶数下标的步沿边正走，奇数下标的步逆走。
    level = 0
    offset = ZERO
    for i in indices:
        assert 0 <= i < 18
        if level == 3:
            level = i % 3
            offset = sub(offset, DIRECTIONS[i])
        else:
            assert level == i % 3
            level = 3
            offset = add(offset, DIRECTIONS[i])
        yield level, offset
    assert level != 3


SWITCH = (0, 13, 1, 15, 3, 16)
SMALL = (0, 13, 1, 14, 5, 9, 0, 14)


def verify_center():
    for path in (SWITCH, SMALL):
        for layer, z in walk(path):
            # 允许每个中间点加上任意模长至多 3/20 的相同初始平移量。
            # 坐标均放大了 18 倍。投影到任一单位方向的损失至多 54/20。
            upper = mul(20, C if layer != 3 else mul(2, C))
            proj = [mul(20, rot(k, z)) for k in range(9)]
            assert all(sign(sub(add(x, upper), mul(54, ONE))) > 0 for x in proj)
            if layer == 3:
                assert any(sign(sub(sub(x, mul(20, C)), mul(54, ONE))) > 0
                           for x in proj)
        if path == SWITCH:
            assert layer == 1 and z == ZERO
        else:
            assert layer == 2
            target = rot(-2, V)
            for _ in range(3):
                target = add(rot(2, target), rot(-2, target))
            assert z == target
            assert sign(sub(mul(18**2, ONE), mul(20**2, square(z)))) > 0
    print("中心换层和小位移已核验")


def mid(x, y):
    z = add(x, y)
    assert all(a % 2 == 0 for a in z)
    return tuple(a // 2 for a in z)


def subdivide(t):
    a, b, c = t
    d, e, f = mid(a, b), mid(b, c), mid(c, a)
    return [(a, d, f), (b, e, d), (c, f, e), (d, e, f)]


def verify_descent():
    # 初始扇区的三块三角形。点和截距放大 18·8 倍。
    scale = 18 * 8
    p = mul(scale, ONE)
    q = mul(scale, root(1))
    r = mul(scale, root(2))
    points = [p, mid(p, q), q, mid(q, r)]
    leaves = {str(i): (ZERO, points[i], points[i + 1]) for i in range(3)}
    for _ in range(3):
        for name, t in list(leaves.items()):
            if name[-1] != "0" and len(name) > 1:
                continue
            del leaves[name]
            for i, small in enumerate(subdivide(t)):
                leaves[name + str(i)] = small
    assert len(leaves) == 30
    for line in (Path(__file__).parent / "descent.txt").read_text().splitlines():
        name, *path = line.split()
        t = leaves.pop(name)
        assert 0 <= len(path) <= 4
        if not path:
            for x in t:
                assert sign(sub(mul((3 * scale)**2, ONE), mul(20**2, square(x)))) > 0
            continue
        for layer, z in walk(list(map(int, path))):
            end = [add(x, mul(8, z)) for x in t]
            upper = mul(8 if layer != 3 else 16, C)
            assert all(sign(add(rot(k, x), upper)) >= 0 for x in end for k in range(9))
            if layer == 3:
                # 用同一个方向保证整个开三角形都在内孔外侧。
                assert any(all(sign(sub(rot(k, x), mul(8, C))) >= 0
                               for x in end) for k in range(9))
        for x, y in zip(t, end):
            drop = sub(square(x), square(y))
            assert sign(sub(mul(1000, drop), mul(scale**2, ONE))) > 0
    assert not leaves
    print("全部 30 个下降区域已核验")


if __name__ == "__main__":
    verify_center()
    verify_descent()
