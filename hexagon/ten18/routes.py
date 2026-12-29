"""正十边形十八等分的换层、单位步和下降证书。只用整数。"""
from verify import Decagon
from math import isqrt
from field import (ZERO, add, sub, scaled, turn, meet, floor_value)
from field import M, approx, floor_modulus

HALF, CORE = 24576, 280000


def check():
    graph = [[] for _ in range(9)]
    model = Decagon(20, 1)
    radii, scale = model.radii, model.scale
    inner = [floor_value(scaled(M, h), 2*scale) for h in radii]
    outer = [floor_modulus(meet(0, h, 1, h), scale) + 1 for h in radii[:3]]
    assert CORE < inner[0] and all(b < a for b, a in zip(outer, inner[1:]))
    print("内切圆半径下界及前三个外接圆半径上界，单位百万分之一", inner, outer)
    v = [turn(i, model.shift) for i in range(20)]
    v += [turn(i-3, model.shift) for i in range(20)]
    for i, p in enumerate(v):
        x, y = approx(p, scale)
        s, t = i % 5, 5 + i % 2 + 2*(i // 20)
        graph[s].append((t, x, y, i+1))
        graph[t].append((s, -x, -y, -i-1))

    def safe(x, y, layer, margin):
        r2 = x*x + y*y
        return any((not q or (outer[q-1] + margin)**2 < r2)
                   and r2 < (inner[q] - margin)**2
                   for q in ((0, 2) if layer < 5 else (1, 3)))

    def word(steps, end, expected):
        s, x, y, z = 0, 0, 0, ZERO
        for i in steps:
            s, dx, dy, _ = next(t for t in graph[s] if t[-1] == i)
            p = v[abs(i)-1]
            z = add(z, p) if i > 0 else sub(z, p)
            x, y = x+dx, y+dy
            assert safe(x, y, s, CORE + 2*len(steps))
        assert s == end and z == expected

    delta = v[0]
    for _ in range(3):
        delta = sub(delta, turn(1, delta))
    length = floor_modulus(delta, scale)
    assert 4*(length+1) < CORE
    print("短步长度向下取整", length)
    word((1, -9, 34, -22), 1, ZERO)
    word((26, -34, 29, -25, 35, -29, 19, -13, 3, -19, 14, -2, 22, -34, 9, -1), 0, delta)

    normals = [approx(turn(i, model.unit), scale) for i in range(10)]

    def support(x, y, group=None):
        # group 为母图法向编号的奇偶性。法向量的每个坐标误差小于一个单位。
        assert abs(x)+abs(y) < 16*M
        lines = normals if group is None else normals[group::2]
        return max(abs(x*a+y*b) for a, b in lines)//M

    def inside(x, y, layer, margin):
        if safe(x, y, layer, margin):
            return True
        h = support(x, y)
        eps = margin + 20
        a, b, c, k = inner
        if layer < 5:
            return h < a-eps or b+eps < h < c-eps
        return (a+eps < h < b-eps
                or (h > c+eps and support(x, y, layer % 2) < k-eps))

    def descend(x, y, s, depth, limit, eps):
        for t, dx, dy, _ in graph[s]:
            a, b = x+dx, y+dy
            if not inside(a, b, t, eps):
                continue
            for u, ex, ey, _ in graph[t]:
                c, d = a+ex, b+ey
                if inside(c, d, u, eps) and (
                    c*c+d*d < limit or (depth > 2 and descend(c, d, u, depth-2, limit, eps))
                ):
                    return True
        return False

    def box(x, y, h, q):
        radius = isqrt(2*h*h)+1
        d = support(x, y)
        if d > inner[q]+radius+20:
            return
        if q and d < inner[1]-radius-20:
            return
        r = isqrt(x*x+y*y)
        if not q and r+1+radius <= CORE:
            return
        eps = radius+12
        assert r > 2*eps+2
        limit = (r-2*eps-2)**2
        for depth in (2, 4, 6):
            if descend(x, y, 0, depth, limit, eps):
                counts[depth//2-1] += 1
                return
        assert h % 2 == 0, (x, y, h, q)
        counts[3] += 1
        for a in (-h//2, h//2):
            for b in (-h//2, h//2):
                box(x+a, y+b, h//2, q)

    for q in (0, 2):
        counts = [0]*4
        for x in range(HALF, outer[q]+HALF+1, 2*HALF):
            for y in range(HALF, outer[q]+HALF+1, 2*HALF):
                box(x, y, HALF, q)
        print("圈号", q, "两步、四步、六步及再细分的方格数", counts)
    print("换层、单位步与下降核验通过。")


if __name__ == "__main__":
    check()
