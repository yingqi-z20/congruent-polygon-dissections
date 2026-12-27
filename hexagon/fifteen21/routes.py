"""正十五边形 21 等分的路径证书。仅需标准库，判断全部用整数。"""

from math import isqrt
from verify import (SCALE, ONE, ZERO, C, V, DIRECTIONS, Q,
                    add, sub, mul, rot, bar, sign, raw, product, norm2, RADII, HEIGHTS, LAMBDA, root)

# 物理坐标近似的单位为 10^-6。精确坐标仍采用 verify.py 的缩放。
M = 10**6
STEP = 20000
ERROR = 14500
CORE = 102000
HOLE = 60000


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

# X 的五层号 0..4，Y 的正负号 5,6。
GRAPH = [[] for _ in range(7)]
for i, (x, y) in enumerate(COORD):
    a, b = i % 5, 5 + i // 15
    GRAPH[a].append((b, x, y, i+1))
    GRAPH[b].append((a, -x, -y, -i-1))

# 每层的例外中心。X 中编号 j 和 j+15 对应正负两个中心。
CENTERS = [[] for _ in range(7)]
for i in range(30):
    j, s = i % 15, (1 if i < 15 else -1)
    CENTERS[j % 5].append((i, rot(j, mul(s, LAMBDA))))
    CENTERS[5 + i // 15].append((j, rot(j, add(LAMBDA, mul(s, V)))))
PUNCTURES = [[(i, *approximate(z)) for i, z in layer] for layer in CENTERS]


def separated(a, b):
    # 大于 2 × 0.06。
    return sign(sub(mul(625, norm2(sub(a, b))), mul(9*SCALE*SCALE, ONE))) > 0


def cluster():
    from itertools import combinations, product as cartesian
    for layer in CENTERS:
        assert all(separated(a, b) for (_, a), (_, b) in combinations(layer, 2))
    assert sign(sub(mul(6, C), mul(5*SCALE, ONE))) > 0
    # 对第零源层，列出每个目标例外中心沿六条边各自拉回的点。
    other = []
    for a, dx, dy, i in GRAPH[0]:
        k, s = (i-1) % 15, (1 if a == 5 else -1)
        slots = []
        for j, q in CENTERS[a]:
            h = sub(q, DIRECTIONS[i-1])
            if j == k:
                assert h == rot(k, LAMBDA)
            elif j == (k + 4*s) % 15:
                assert h == mul(-1, rot(k, LAMBDA))
            else:
                assert all(separated(h, z) for _, z in CENTERS[0])
                slots.append(h)
        assert len(slots) == 13
        other.append(slots)
    # 三个不同出边若都来自非预期中心，三个拉回点中至少有一对相距大于 0.12。
    for triple in combinations(other, 3):
        for a, b in cartesian(*triple[:2]):
            if not separated(a, b):
                assert all(separated(a, c) or separated(b, c) for c in triple[2])
    print("例外中心、环边及普通源点的出口全部核验通过。")


OUTER = [floor_real(mul(M, t), SCALE) + 1 for t in RADII]
INNER = [floor_real(mul(M, t), SCALE) for t in HEIGHTS]


def zone(r2, q, e):
    return ((not q or (OUTER[q-1] + e)**2 < r2)
            and r2 < (INNER[q] - e)**2)


def safe(x, y, layer, e, omit=-1):
    r2 = x*x + y*y
    if not any(zone(r2, q, e) for q in ((1, 3) if layer < 5 else (0, 2, 4))):
        return False
    return all((i % 15 == omit or (x-u)**2 + (y-v)**2 > (HOLE+e)**2)
               for i, u, v in PUNCTURES[layer])


def word(seq, end, displacement):
    a, p, x, y = 5, ZERO, 0, 0
    for k in seq:
        a, dx, dy, _ = next(e for e in GRAPH[a] if e[-1] == k)
        p = add(p, mul(1 if k > 0 else -1, DIRECTIONS[abs(k)-1]))
        x, y = x + dx, y + dy
        assert safe(x, y, a, CORE + 2*len(seq) + 2)
    assert a == end and p == displacement


def local():
    delta = add(V, rot(7, V))
    for _ in range(2):
        delta = sub(delta, rot(1, delta))
    size = norm2(delta)
    assert sign(sub(mul(10**6, size), mul(SCALE*SCALE*57**2, ONE))) > 0
    assert sign(sub(mul(10**6, size), mul(SCALE*SCALE*58**2, ONE))) < 0
    tr = (-7, 12, -15, 20, -26, 6, -2, 27, -23, 3, -9, 24, -22, 17, -16, 1)
    word(tr, 5, delta)
    # 六步到达负层，位移 U^3 delta。再走 J U^3 tr 消去位移。
    def reflect(k):
        i = abs(k) - 1
        return (1 if k > 0 else -1) * (1 + (-i-3) % 15 + 15*(i < 15))
    switch = (-1, 16, -17, 27, -30, 20) + tuple(map(reflect, tr))
    word(switch, 6, ZERO)
    print("16 步平移和 22 步换层均已验证。")


def descend(x, y, a, depth, limit, prev=0):
    for b, dx, dy, i in GRAPH[a]:
        if i == -prev:
            continue
        u, v = x + dx, y + dy
        # 第一步若落在所对应的两个源例外中心的邻域，
        # 则初点落在目标例外邻域，与普通初点矛盾。这两项可略去。
        skip = (-i-1) % 15 if not prev else -1
        if not safe(u, v, b, ERROR, skip):
            continue
        for c, du, dv, j in GRAPH[b]:
            if j == -i:
                continue
            s, t = u + du, v + dv
            success = s*s + t*t < limit
            if not success and depth == 2:
                continue
            if safe(s, t, c, ERROR) and (success or descend(s, t, c, depth-2, limit, j)):
                return True
    return False


def check():
    assert STEP*STEP < 2*(ERROR-16)**2
    # 0 到 24 度的扇区落在 0 <= y <= x/2 内。
    co, si = approximate(mul(SCALE, root(1)))
    assert 2*si + 4 < co
    # 12 度方向是外法线。
    nx, ny = approximate(mul(-SCALE, root(8)))
    assert nx > 0 and ny > 0
    for q in (0, 2, 4):
        count = [0, 0, 0]
        for x in range(0, 7*M+1, STEP):
            for y in range(0, x//2+STEP+1, STEP):
                r2 = x*x + y*y
                if r2 < ((INNER[q-1] if q else CORE)-ERROR)**2:
                    continue
                if r2 > (OUTER[q]+ERROR)**2:
                    continue
                if nx*x + ny*y > (INNER[q]+1+ERROR)*M:
                    continue
                limit = (isqrt(r2) - 2*ERROR - 1)**2
                for depth in (2, 4, 6):
                    if descend(x, y, 5, depth, limit):
                        count[depth//2-1] += 1
                        break
                else:
                    raise AssertionError((q, x, y))
        print("圈号", q, "2、4、6 步下降的格心数", count)


if __name__ == "__main__":
    cluster()
    local()
    check()
