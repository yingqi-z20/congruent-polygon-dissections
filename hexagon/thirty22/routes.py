"""正三十边形 22 等分的路径证书。仅用标准库，所有判断均用整数。"""

from collections import defaultdict
from math import isqrt
from verify import (SCALE, ONE, ZERO, A, B, K, W, CENTERS, LAMBDA, DIRECTIONS,
                    INVERSE, Q, add, sub, mul, rot, turn, bar, sign, raw, product, norm2)

# 平面坐标按原坐标除以 1+V。近似值均为一百万倍的整数。
M = 10**6
STEP = 40000
ERROR = 29000
CORE = 110000
PAD = 26000


def floor_real(x, scale):
    k = raw(x) // (2*Q**3*scale)
    while sign(sub(x, mul(scale*k, ONE))) < 0:
        k -= 1
    while sign(sub(x, mul(scale*(k+1), ONE))) >= 0:
        k += 1
    assert sign(sub(x, mul(scale*k, ONE))) >= 0
    assert sign(sub(x, mul(scale*(k+1), ONE))) < 0
    return k


def approximate(p, s):
    x = floor_real(mul(M, p), s)
    d = sub(rot(-1, p), rot(1, p))
    t = sub(p, bar(p))
    y2 = floor_real(mul(-M*M, product(t, t)), 4*s*s)
    y = sign(d)*isqrt(y2)
    return x, y


def floor_length(p, s=SCALE):
    return isqrt(floor_real(mul(M*M, norm2(p)), s*s))


INNER = [floor_length(product(t, INVERSE)) for t in (A, B, K)]
OUTER = [floor_length(product(product(t, W), INVERSE))+1 for t in (A, B, K)]
assert floor_length(mul(25, W), 1000) < PAD
assert INNER[1] > 1640000

# 源层 0..4，目标层 (0,0)..(0,2), (1,0)..(1,2) 依次编号 5..10。
VECTORS = [turn(j-j//30, ONE) for j in range(60)]
GRAPH = [[] for _ in range(11)]
for i, v in enumerate(VECTORS):
    assert product(DIRECTIONS[i], INVERSE) == mul(SCALE, v)
    x, y = approximate(v, 1)
    a, b = (i-3*(i//30)) % 5, 5+i%3+3*(i//30)
    GRAPH[a].append((b, x, y, i+1))
    GRAPH[b].append((a, -x, -y, -i-1))


def mirror(x):
    return turn(-1, bar(x))


def pair(s, q):
    return mirror(q) if s else q


def layer(s, j):
    return (-j if s else j-3) % 5


def target(s, j):
    return 5+3*s+(-j if s else j) % 3


def core_label(s, j, d):
    return 30*s+((-1 if s else 1)*(j+d)) % 30


def center(g, s, j):
    """g=0 为内盘例外中心，g=1,2 为外环例外中心。返回 1000 倍坐标。"""
    return pair(s, turn(j-3, CENTERS[g]))


def tcenter(s, j):
    return mul(1000, pair(s, turn(j-3, add(LAMBDA, turn(15, ONE)))))


EX = [[] for _ in range(5)]
for g in range(3):
    for s in range(2):
        for j in range(30):
            EX[layer(s, j)].append(approximate(center(g, s, j), 1000))


def separated(a, b):
    # 两个近似中心的总误差小于 4 个百万分点。
    return (a[0]-b[0])**2 + (a[1]-b[1])**2 > (2*PAD+4)**2


def distinct(pts):
    for i, a in enumerate(pts):
        assert all(separated(a, b) for b in pts[:i])


def check_exceptions():
    for group in EX:
        distinct(group)
    images = defaultdict(list)
    cycle = {}
    for s in range(2):
        for j in range(30):
            cycle[s, j] = tcenter(s, j)
            assert floor_length(cycle[s, j], 1000) < 760000
    for b in range(5, 11):
        distinct([approximate(z, 1000) for (s, j), z in cycle.items() if target(s, j) == b])
    for g in range(3):
        for s in range(2):
            for j in range(30):
                x = center(g, s, j)
                r = floor_length(x, 1000)
                assert (380000 < r < 460000) if g == 0 else (2000000 < r < 2100000)
                for b, dx, dy, m in GRAPH[layer(s, j)]:
                    k = m-1
                    y = add(x, mul(1000, VECTORS[k]))
                    coord = approximate(y, 1000)
                    h = []
                    for (t, l), z in cycle.items():
                        if target(t, l) != b:
                            continue
                        if z == y:
                            h.append((t, l))
                        else:
                            assert separated(coord, approximate(z, 1000))
                    if g == 0 and k == core_label(s, j, 12):
                        assert h == [(s, j)]
                    elif g == 0 and k == core_label(s, j, 17):
                        assert h == [(s, (j+8)%30)]
                    else:
                        assert not h
                    images[b].append((coord, g, s, j, k, h))

    # 同层各像间，能离得近的只有环上的两种入边，
    # 以及至多一个外环位置和一个内盘位置的像。
    seen = defaultdict(set)
    pairs = 0
    for row in images.values():
        for i, (a, g, s, j, k, h) in enumerate(row):
            for b, f, t, l, m, z in row[:i]:
                if separated(a, b):
                    continue
                if g == f == 0:
                    assert z == h and len(h) == 1
                    pairs += 1
                else:
                    assert g > 0 and f == 0 and not z and not h
                    seen[g, s, j].add(k)
    assert pairs == 60
    assert all(len(d) <= 1 for d in seen.values())
    print("例外位置和每个候选偶环的邻接关系已核验。")


def ordinary(x, y, a, e):
    return all((x-u)**2+(y-v)**2 > (PAD+e+2)**2 for u, v in EX[a])


def safe(x, y, a, e):
    r2 = x*x+y*y
    if a < 5:
        in_zone = (r2 < (INNER[0]-e)**2 or
                   (OUTER[1]+e)**2 < r2 < (INNER[2]-e)**2)
        return in_zone and ordinary(x, y, a, e)
    return (OUTER[0]+e)**2 < r2 < (1640000-e)**2


def positive(x, y, u, v, e):
    # 普通源点到外半径小于 1.64 的目标点，另需避开一类零边。
    return (x*x+y*y < (350000-e)**2 or x*x+y*y > (440000+e)**2
            or u*u+v*v < (1200000-e)**2)


def word(seq, end, displacement):
    a, p, x, y = 0, ZERO, 0, 0
    e = CORE + 2*len(seq)
    assert safe(x, y, a, e)
    for k in seq:
        b, dx, dy, _ = next(v for v in GRAPH[a] if v[-1] == k)
        p = add(p, mul(1 if k > 0 else -1, VECTORS[abs(k)-1]))
        u, v = x+dx, y+dy
        assert safe(u, v, b, e)
        if a < 5:
            assert positive(x, y, u, v, e)
        else:
            assert positive(u, v, x, y, e)
        x, y, a = u, v, b
    assert a == end and p == displacement


def local():
    delta = ONE
    for _ in range(2):
        delta = sub(delta, turn(1, delta))
    assert 43000 < floor_length(delta, 1) < 44000
    word((1, -16, 49, -40, 12, -27, 22, -4, 37, -49, 1, -10, 43, -46, 13, -1), 0, delta)
    word((1, -19, 47, -35), 1, ZERO)
    print("16 步平移和 4 步换层均已验证。")


def descend(x, y, a, depth, limit):
    for b, dx, dy, _ in GRAPH[a]:
        u, v = x+dx, y+dy
        if not safe(u, v, b, ERROR) or not positive(x, y, u, v, ERROR):
            continue
        for c, du, dv, _ in GRAPH[b]:
            s, t = u+du, v+dv
            success = s*s+t*t < limit
            if not success and depth == 2:
                continue
            if safe(s, t, c, ERROR) and positive(s, t, u, v, ERROR):
                if success or descend(s, t, c, depth-2, limit):
                    return True
    return False


def check():
    assert STEP*STEP < 2*(ERROR-12)**2
    for q in (0, 2):
        count = [0, 0, 0]
        for x in range(0, OUTER[q]+STEP+1, STEP):
            for y in range(0, OUTER[q]+STEP+1, STEP):
                r2 = x*x+y*y
                if r2 < ((INNER[q-1] if q else CORE)-ERROR)**2:
                    continue
                if r2 > (OUTER[q]+ERROR)**2:
                    continue
                limit = (isqrt(r2)-2*ERROR-1)**2
                for depth in (2, 4, 6):
                    if descend(x, y, 0, depth, limit):
                        count[depth//2-1] += 1
                        break
                else:
                    raise AssertionError((q, x, y))
        print("圈号", q, "2、4、6 步下降的格心数", count)


if __name__ == "__main__":
    check_exceptions()
    local()
    check()
