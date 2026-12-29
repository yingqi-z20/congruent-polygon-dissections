"""正十边形十六等分的换层、单位步和下降证书。只用整数。"""
from verify import Decagon
from math import isqrt
from cycleflow import (ZERO, add, sub, scaled, turn, meet, floor_value)
from centerroutes import M, approx, floor_modulus

STEP, ERROR, CORE = 25000, 18000, 170000


def check():
    graph = [[] for _ in range(8)]
    model = Decagon(30, 1)
    radii, scale = model.radii, model.scale
    inner = [floor_value(scaled(M, h), 2*scale) for h in radii]
    outer = [floor_modulus(meet(0, h, 1, h), scale) + 1 for h in radii[:3]]
    assert CORE < inner[0] and all(b < a for b, a in zip(outer, inner[1:]))
    print("内切圆半径下界及前三个外接圆半径上界，单位百万分之一", inner, outer)
    v = [turn(i, model.unit) for i in range(30)]
    for i, p in enumerate(v):
        x, y = approx(p, scale)
        s, t = i % 5, 5 + i % 3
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

    delta = sub(add(v[0], v[2]), scaled(2, v[1]))
    assert floor_modulus(delta, scale) == 43704
    word((11, -23, 28, -16, 21, -3), 2, ZERO)
    word((26, -14, 9, -30, 25, -7, 12, -21, 1, -19, 14, -23, 3, -6, 1, -4, 19, -1), 0, delta)

    def descend(x, y, s, depth, limit):
        for t, dx, dy, _ in graph[s]:
            a, b = x+dx, y+dy
            if not safe(a, b, t, ERROR):
                continue
            for u, ex, ey, _ in graph[t]:
                c, d = a+ex, b+ey
                if safe(c, d, u, ERROR) and (
                    c*c+d*d < limit or (depth > 2 and descend(c, d, u, depth-2, limit))
                ):
                    return True
        return False

    assert STEP**2 < 2*(ERROR-12)**2 and CORE > 3*ERROR+1
    for q in (0, 2):
        counts = [0, 0, 0]
        for x in range(0, outer[q]+STEP+1, STEP):
            for y in range(0, outer[q]+STEP+1, STEP):
                r2 = x*x+y*y
                if r2 < ((inner[1] if q else CORE)-ERROR)**2 or r2 > (outer[q]+ERROR)**2:
                    continue
                limit = (isqrt(r2)-2*ERROR-1)**2
                for depth in (2, 4, 6):
                    if descend(x, y, 0, depth, limit):
                        counts[depth//2-1] += 1
                        break
                else:
                    raise AssertionError((q, x, y))
        print("圈号", q, "两步、四步、六步下降的格心数", counts)
    print("换层、单位步与下降核验通过。")


if __name__ == "__main__":
    check()
