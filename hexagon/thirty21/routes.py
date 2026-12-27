"""正三十边形 21 等分的路径证书。仅需标准库，判断全部用整数。"""

from math import isqrt
from verify import (SCALE, ONE, ZERO, A, B, C, K, W, UNIT_COORD, DIRECTIONS, Q,
                    add, sub, mul, rot, bar, sign, raw, product, norm2, turn, LAMBDA)
# 物理坐标近似的单位为 10^-6。精确坐标仍采用 verify.py 的缩放。
M = 10**6
STEP = 40000
ERROR = 29000
CORE = 170000


def floor_real(x, scale):
    """向下取整 Re(x)/scale，先估计再作精确比较。"""
    k = raw(x) // (2*Q**3*scale)
    while sign(sub(x, mul(scale*k, ONE))) < 0:
        k -= 1
    while sign(sub(x, mul(scale*(k+1), ONE))) >= 0:
        k += 1
    assert sign(sub(x, mul(scale*k, ONE))) >= 0
    assert sign(sub(x, mul(scale*(k+1), ONE))) < 0
    return k


def approximate(p):
    x = floor_real(mul(M, p), SCALE)
    d = sub(rot(-1, p), rot(1, p))
    t = sub(p, bar(p))
    y2 = floor_real(mul(-M*M, product(t, t)), 4*SCALE*SCALE)
    y = sign(d) * isqrt(y2)
    return x, y


COORD = list(map(approximate, DIRECTIONS))


# 五个源层编号 0 至 4，两个目标层编号 5 和 6。
GRAPH = [[] for _ in range(7)]
for i in range(30):
    x, y = COORD[i % 30]
    a, b = i % 5, 5 + i % 2
    GRAPH[a].append((b, x, y, i+1))
    GRAPH[b].append((a, -x, -y, -i-1))


def floor_length(p):
    """长度乘百万后向下取整。"""
    return isqrt(floor_real(mul(M*M, norm2(p)), SCALE*SCALE))


INNER = [floor_length(t) for t in (A, B, C, K)]
OUTER = [floor_length(product(t, W)) + 1 for t in (A, B, C)]


def zone(r2, q, e):
    return ((not q or (OUTER[q-1] + e)**2 < r2)
            and r2 < (INNER[q] - e)**2)


CENTERS = [[] for _ in GRAPH]
for i in range(30):
    CENTERS[i % 5].append((i, turn(i, LAMBDA)))
    CENTERS[5 + i % 2].append((i, turn(i, add(LAMBDA, DIRECTIONS[10]))))
PUNCTURES = [[approximate(x) for _, x in layer] for layer in CENTERS]


def separated(p, q):
    # 超过 0.072
    return sign(sub(mul(1000**2, norm2(sub(p, q))), mul((72*SCALE)**2, ONE))) > 0


def cluster():
    from itertools import combinations
    for points in CENTERS:
        assert all(separated(x, y) for (_, x), (_, y) in combinations(points, 2))
    assert sign(sub(mul(36**2, ONE), mul(35**2, norm2(W)))) > 0
    # 按目标层检查所有源中心沿六条边的像。重合只发生在预期的候选环上。
    for t in range(2):
        expected = dict(CENTERS[5+t])
        images = []
        for j in range(30):
            x = turn(j, LAMBDA)
            for k in range(j % 5, 30, 5):
                if k % 2 != t:
                    continue
                h = add(x, DIRECTIONS[k])
                if (k-j) % 30 == 10:
                    assert h == expected[j]
                elif (k-j) % 30 == 20:
                    assert h == expected[(j-4) % 30]
                else:
                    assert all(separated(h, y) for y in expected.values())
                    images.append(h)
        assert len(images) == 60 and all(separated(x, y) for x, y in combinations(images, 2))
    print("例外中心、候选环边及普通目标点的出口全部验证通过。")


def safe(x, y, layer, e):
    r2 = x*x + y*y
    if not any(zone(r2, q, e) for q in ((0, 2) if layer < 5 else (1, 3))):
        return False
    return all((x-u)**2 + (y-v)**2 > (36000 + e + 2)**2
               for u, v in PUNCTURES[layer])


def word(seq, end, displacement):
    a, p, x, y = 0, ZERO, 0, 0
    for k in seq:
        a, dx, dy, _ = next(e for e in GRAPH[a] if e[-1] == k)
        p = add(p, mul(1 if k > 0 else -1, DIRECTIONS[(abs(k)-1) % 30]))
        x, y = x + dx, y + dy
        assert safe(x, y, a, CORE + 2*len(seq))
    assert a == end and p == displacement


def local():
    delta = UNIT_COORD
    for _ in range(3):
        delta = sub(delta, rot(1, delta))
    size = norm2(delta)
    assert sign(sub(mul(10**6, size), mul(SCALE*SCALE*71**2, ONE))) > 0
    assert sign(sub(mul(10**6, size), mul(SCALE*SCALE*72**2, ONE))) < 0
    word((1, -3, 18, -22, 7, -11, 6, -4, 14, -12, 22, -20, 30, -28, 13, -11), 0, delta)
    word((11, -13, 8, -6, 1, -3), 2, ZERO)
    print("16 步平移和 6 步换层均已验证。")


def descend(x, y, a, depth, limit):
    for b, dx, dy, k in GRAPH[a]:
        u, v = x + dx, y + dy
        if not safe(u, v, b, ERROR):
            continue
        for c, du, dv, j in GRAPH[b]:
            s, t = u + du, v + dv
            success = s*s + t*t < limit
            if not success and depth == 2:
                continue
            if safe(s, t, c, ERROR) and (success or descend(s, t, c, depth - 2, limit)):
                return True
    return False


def check():
    assert STEP*STEP < 2*(ERROR-12)**2
    for q in (0, 2):
        count = [0, 0]
        for x in range(0, OUTER[q]+STEP+1, STEP):
            for y in range(0, OUTER[q]+STEP+1, STEP):
                r2 = x*x + y*y
                if r2 < ((INNER[q-1] if q else CORE)-ERROR)**2:
                    continue
                if r2 > (OUTER[q]+ERROR)**2:
                    continue
                limit = (isqrt(r2) - 2*ERROR - 1)**2
                for depth in (2, 4):
                    if descend(x, y, 0, depth, limit):
                        count[depth//2-1] += 1
                        break
                else:
                    raise AssertionError((q, x, y))
        print("圈号", q, "2、4 步下降的格心数", count)


if __name__ == "__main__":
    cluster()
    local()
    check()
