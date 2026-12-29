"""中心盘内的路径和全域下降。以整数核验，沿用 candidate_routes.py 的路径字。"""
from math import isqrt
from cycleflow import (Model, add, sub, scaled, turn, times_g, bar, meet,
                       real2, sign, floor_value, ZERO)

ONE = (1, 0, 0, 0)
G = times_g(ONE)
M = 10**6
STEP, ERROR, CORE = 25000, 18000, 100000


def product(a, b):
    z = (0, 0, 0, 0)
    for k in reversed(a):
        z = add(times_g(z), scaled(k, b))
    return z


def square(a):
    return product(a, a)


def modulus_squared(p):
    a, b = p[:4], p[4:]
    return add(add(square(a), square(b)), times_g(product(a, b)))


def floor_modulus(p, scale):
    return isqrt(floor_value(scaled(M*M, modulus_squared(p)), scale*scale))


def approx(p, scale):
    # 实部向下取整，虚部向零取整。单位为百万分之一。
    x = floor_value(scaled(M, real2(p)), 2*scale)
    y = sign(p[4:])*floor_modulus(sub(p, bar(p)), 2*scale)
    return x, y


def check(mod):
    model = Model(mod, 30, 1)
    scale, first = model.scale, mod == 6
    radii = model.radii
    if first:
        a, b, c, k = radii
        d = scaled(4*scale, (-3, 0, 1, 0))
        assert times_g(d) == k
        assert scaled(16, add(square(a), sub(square(c), square(b)))) == \
            scaled(3, product(square(d), times_g(add(G, scaled(2, ONE)))))
    else:
        b, c, k = radii
        assert scaled(13, sub(square(c), square(b))) == scaled(3, square(k))
    # Q(h) 的内、外接半径界。P15 只用内接半径，外接半径不用于下降。
    inner = [floor_value(scaled(M, h), 2*scale) for h in radii]
    outer = [floor_modulus(meet(0, h, 1, h), scale)+1 for h in radii]
    if first:
        outer[-1] = floor_value(scaled(M, d), scale)+1
    assert all(2*CORE < a < b for a, b in zip(inner, outer))
    assert all(x < y for x, y in zip(outer, inner[1:]))
    # 第一例整体旋转 -12° 后走格点，圆盘安全界在旋转下不变。
    edges = [turn(-int(first), v) for v in model.dirs]
    graph = [[] for _ in range(10+mod)]
    for j, v in enumerate(edges):
        i, t = j % 5+5*(j//30), 10+j % mod
        x, y = approx(v, scale)
        graph[i].append((t, x, y, j+1))
        graph[t].append((i, -x, -y, -j-1))

    def safe(x, y, layer, margin):
        r2 = x*x+y*y
        rings = (0, 2) if (layer < 10) == first else ((1, 3) if first else (1,))
        return any((not q or (outer[q-1]+margin)**2 < r2)
                   and r2 < (inner[q]-margin)**2 for q in rings)

    def word(seq, u, end, target):
        z, x, y = ZERO, 0, 0
        for i in seq:
            u, dx, dy, _ = next(a for a in graph[u] if a[-1] == i)
            v = edges[abs(i)-1]
            z = add(z, v) if i > 0 else sub(z, v)
            x, y = x+dx, y+dy
            assert safe(x, y, u, CORE+2*len(seq))
        assert u == end and z == target

    delta = sub(sub(model.unit, turn(1, model.unit)),
                sub(turn(1, model.unit), turn(2, model.unit)))
    assert floor_modulus(delta, scale) == 43704
    if first:
        word((6,-54,49,-1,11,-41,31,-43,38,-20,5,-35,55,-37,32,-2), 0, 1, ZERO)
        word((21,-51,56,-26,1,-31), 0, 5, ZERO)
        word((1,-31,36,-6,21,-57,52,-34,54,-18,3,-21), 0, 0, delta)
    else:
        word((-25,15,-42,32), 10, 11, ZERO)
        word((-43,53,-26,21,-54,59,-20,10,-58,43,-10,25), 10, 10, delta)

    def descend(x, y, u, depth, limit):
        for t, dx, dy, _ in graph[u]:
            a, b = x+dx, y+dy
            if not safe(a, b, t, ERROR):
                continue
            for v, ex, ey, _ in graph[t]:
                c, d = a+ex, b+ey
                if safe(c, d, v, ERROR) and (
                    c*c+d*d < limit or (depth > 2 and descend(c, d, v, depth-2, limit))
                ):
                    return True
        return False

    assert STEP**2 < 2*(ERROR-12)**2 and CORE > 3*ERROR+1
    for q in (0, 2):
        counts = [0]*3
        for x in range(0, outer[q]+STEP+1, STEP):
            for y in range(0, outer[q]+STEP+1, STEP):
                r2 = x*x+y*y
                if r2 < ((inner[q-1] if q else CORE)-ERROR)**2 or r2 > (outer[q]+ERROR)**2:
                    continue
                limit = (isqrt(r2)-2*ERROR-1)**2
                for depth in (2, 4, 6):
                    if descend(x, y, 0 if first else 10, depth, limit):
                        counts[depth//2-1] += 1
                        break
                else:
                    raise AssertionError((q, x, y))
        print("圈号", q, "两步、四步、六步下降的格心数", counts)
    print("面积、换层、单位步与下降核验通过。")
