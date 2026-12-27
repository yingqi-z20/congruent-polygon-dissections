"""正三十边形 21 等分。分圆算术和切室程序改编自 odd8/fifteen40/verify.py。"""

import gzip
from bisect import bisect_left, bisect_right
from functools import cache
from pathlib import Path


if not __debug__:
    raise RuntimeError("请去掉 -O，复核需要启用 assert")


# A=exp(2*pi*i/3)，B=exp(2*pi*i/5)，U=exp(2*pi*i/15)=A²B²。
# 以 1,B,B²,B³,A,AB,AB²,AB³ 为整数基。
ZERO = (0,) * 8
ONE = (1, 0, 0, 0, 0, 0, 0, 0)
N = 15
SCALE = 60


def mul(c, x):
    return tuple(c * a for a in x)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def rot(k, x):
    """乘 U^k，分别用 1+A+A²=0 及 1+B+B²+B³+B⁴=0 约化。"""
    p, q = 2*k % 3, 2*k % 5
    r = x[:4] + (0,)
    s = x[4:] + (0,)
    a, b, c, d, u = r[-q:] + r[:-q]
    e, f, g, h, v = s[-q:] + s[:-q]
    a, b, c, d = a-u, b-u, c-u, d-u
    e, f, g, h = e-v, f-v, g-v, h-v
    if p == 0:
        return a, b, c, d, e, f, g, h
    if p == 1:
        return -e, -f, -g, -h, a-e, b-f, c-g, d-h
    return e-a, f-b, g-c, h-d, -a, -b, -c, -d


def bar(x):
    a, b, c, d, e, f, g, h = x
    return (a-b-e+f, f-b, d-b-h+f, c-b-g+f, f-e, f, f-h, f-g)


def root(k):
    return rot(k, ONE)


# u=U+U^-1=2*cos(24°)，在 1.8 到 2 之间，且是下面四次式在该区间内唯一的根。
def quartic(p, q):
    return p**4 - p**3*q - 4*p**2*q**2 + 4*p*q**3 + q**4


Q = 10**14
L = 182709091528520
assert 9*Q < 5*L < 10*Q and quartic(L, Q) < 0 < quartic(L + 1, Q)


def real_coeffs(x):
    """返回 2 Re(x) 关于 1,u,u²,u³ 的系数。"""
    a, b, c, d, e, f, g, h = x
    r = b-c-d-f
    return (2*a-c-d-e+2*f+g, -3*r-4*g+h, -f, r+g)


def sign(x):
    """Re(x) 的严格符号。u 的次数为 4。"""
    a, b, c, d = real_coeffs(x)
    if not (a or b or c or d):
        return 0
    p, q = L, Q
    while True:
        t = a*q**3 + b*p*q**2 + c*p**2*q + d*p**3
        err = (abs(b) + 4*abs(c) + 12*abs(d))*q**2
        if abs(t) > err:
            return 1 if t > 0 else -1
        p, q = 2*p, 2*q
        if quartic(p + 1, q) < 0:
            p += 1


def raw(x):
    """排序用整数近似。另以 sign 逐对检查顺序。"""
    a, b, c, d = real_coeffs(x)
    return a*Q**3 + b*L*Q**2 + c*L**2*Q + d*L**3



def product(x, y):
    """环 Z[U] 中相乘，不除去 SCALE。"""
    r = ZERO
    for j, a in enumerate(x):
        if a:
            r = add(r, mul(a, rot(5*(j//4) + 3*(j%4), y)))
    return r


def norm2(x):
    return product(x, bar(x))



# 几何量均放大 SCALE 倍。V=-U^8 是本原三十次单位根。
def turn(k, p):
    return mul((-1 if k % 2 else 1), rot(8*k, p))


def half(x):
    assert all(a % 2 == 0 for a in x)
    return tuple(a // 2 for a in x)


def real_part(x):
    return half(add(x, bar(x)))


UNIT_COORD = mul(SCALE, ONE)
V = turn(1, ONE)
G = add(V, bar(V))
def cosine(j):
    return real_part(turn(j, UNIT_COORD))


A = add(cosine(1), add(cosine(4), cosine(13)))
B = add(cosine(1), add(cosine(4), cosine(5)))
C = add(UNIT_COORD, add(cosine(1), add(cosine(4), cosine(7))))
K = mul(7, cosine(5))
assert mul(7, add(sub(norm2(C), norm2(B)), norm2(A))) == mul(2, norm2(K))
assert all(x % SCALE == 0 for x in add(sub(A, B), C))
# P30 的右边端点是 h W 和 h bar(W)，W=2V/(1+V)。
acc = ZERO
for i in range(14):
    acc = add(acc, mul(2*(14-i), turn(16*i+1, ONE)))
assert all(x % 15 == 0 for x in acc)
W = tuple(x//15 for x in acc)
assert product(W, add(ONE, V)) == mul(2, V)
assert add(W, bar(W)) == mul(2, ONE)
assert sign(sub(mul(SCALE*SCALE, ONE), norm2(sub(W, ONE)))) > 0
assert sign(sub(norm2(K), norm2(product(C, W)))) > 0
RADII = (A, B, C, K)
assert all(sign(sub(v, u)) > 0 for u, v in zip((ZERO, A, B, C), RADII))
DIRECTIONS = tuple(turn(j, UNIT_COORD) for j in range(30))
DIR = tuple(range(0, 30, 5))

# (1-V^4)lambda=V^24-V^10。用 V^4 是本原十五次单位根求出 lambda。
acc = ZERO
for j in range(14):
    acc = add(acc, mul(14-j, turn(4*j, sub(DIRECTIONS[24], DIRECTIONS[10]))))
assert all(a % 15 == 0 for a in acc)
LAMBDA = tuple(a//15 for a in acc)
assert bar(LAMBDA) == LAMBDA and sign(LAMBDA) > 0
assert add(LAMBDA, DIRECTIONS[10]) == add(turn(4, LAMBDA), DIRECTIONS[24])


def grid():
    with open(Path(__file__).parent / "grid.txt", encoding="ascii") as f:
        tables = []
        for size in (208, 310, 315, 315, 310):
            table = [tuple(map(int, f.readline().split())) for _ in range(size)]
            assert all(len(h) == 8 and bar(h) == h for h in table)
            assert all(sign(sub(v, u)) > 0 for u, v in zip(table, table[1:]))
            tables.append(table)
        assert not f.read()
    support = set(RADII) | {mul(-1, h) for h in RADII}
    S = list(map(set, tables))
    for i in range(5):
        assert S[i] == S[-i % 5] == {mul(-1, h) for h in S[i]}
        assert set(RADII[:3]) <= S[i]
    # 检查每个可能经过源区的目标边的逆平移。
    for k in range(15):
        for j in DIR:
            z = real_part(rot(-k, DIRECTIONS[j]))
            for t in support:
                h = add(t, z)
                if sign(sub(norm2(C), norm2(h))) >= 0:
                    assert h in S[-2*k % 5]
    return tables


# 直线记作 (j,eps,B)，方程 P+eps U^{2j} bar(P)=B。
# eps=+1 的直线垂直 U^j，eps=-1 的平行 U^j。
def grid_line(j, h):
    return (j, 1, mul(-2, rot(j, h)))


@cache
def meet(l1, l2):
    j, s, b = l1
    k, t, c = l2
    # (1-a)P=b-ac，a=s t U^{2(j-k)}。
    def times_a(x):
        return mul(s * t, rot(2 * (j - k), x))
    assert times_a(ONE) != ONE
    # a^30=1，(1-a)(29+28a+...+a^28)=30。
    r, acc = sub(b, times_a(c)), ZERO
    for m in range(29, 0, -1):
        acc = add(acc, mul(m, r))
        r = times_a(r)
    assert all(v % 30 == 0 for v in acc)
    p = tuple(v // 30 for v in acc)
    assert sub(p, times_a(p)) == sub(b, times_a(c))
    return p


def cut(poly, j, h):
    line = grid_line(j, h)
    # 顶点附着的是从前一顶点指向它的那条直线。
    left, right = [], []
    prev = sign(add(rot(-j, poly[-1][0]), h))
    for p, edge in poly:
        cur = sign(add(rot(-j, p), h))
        if prev * cur < 0:
            q = meet(edge, line)
            left.append((q, edge if prev > 0 else line))
            right.append((q, edge if prev < 0 else line))
        if cur >= 0:
            left.append((p, line if cur == 0 and prev < 0 else edge))
        if cur <= 0:
            right.append((p, line if cur == 0 and prev > 0 else edge))
        prev = cur
    assert len(left) >= 3 and len(right) >= 3
    return left, right




def chambers():
    table = grid()
    def sector(h):
        w = product(h, W)
        return [(ZERO, (5, 1, ZERO)), (h, (0, -1, ZERO)),
                (w, grid_line(0, mul(-1, h))),
                (turn(1, w), grid_line(8, h)),
                (turn(2, w), grid_line(1, mul(-1, h)))]
    polys, poly = [sector(A)], sector(C)
    for j, h in ((0, mul(-1, B)), (8, B), (1, mul(-1, B))):
        left, right = cut(poly, j, h)
        poly, ring = (left, right) if j == 8 else (right, left)
        polys.append(ring)
    for j in range(N):
        heights = table[-2*j % 5]
        keys = list(map(raw, heights))
        # 将每个投影 p 与有序截距表归并。用严格符号复核每个插入位置。
        @cache
        def locate(p):
            x = mul(-1, rot(-j, p))
            lo = bisect_left(keys, raw(x))
            hi = bisect_right(keys, raw(x))
            assert lo == 0 or sign(sub(x, heights[lo - 1])) > 0
            assert hi == len(heights) or sign(sub(heights[hi], x)) > 0
            assert lo == hi or sign(sub(x, heights[lo])) == 0
            return lo, hi
        nxt = []
        for poly in polys:
            ranges = [locate(p) for p, _ in poly]
            lower = min(hi for lo, hi in ranges)
            upper = max(lo for lo, hi in ranges)
            for h in heights[lower:upper]:
                first, poly = cut(poly, j, h)
                nxt.append(first)
            nxt.append(poly)
        locate.cache_clear()
        polys = nxt
    return polys


def check_cell(poly):
    # 同时检查各顶点及每条边法向、来向，所有边均沿逆时针。
    for i, (p, (j, e, b)) in enumerate(poly):
        prev = poly[i - 1][0]
        for x in (prev, p):
            assert add(x, mul(e, rot(2 * j, bar(x)))) == b
        d = sub(p, prev)
        other = sub(poly[(i + 1) % len(poly)][0], p)
        # Im(bar(d)*other)>0，用 U^-1-U 给出实部符号。
        # 先将 d 转到实轴或虚轴，再比较两个分量。
        d = rot(-j, d)
        other = rot(-j, other)
        if e == -1:
            assert sign(d) * sign(sub(rot(-1, other), rot(1, other))) > 0
        else:
            assert -sign(other) * sign(sub(rot(-1, d), rot(1, d))) > 0


UNIT = 103079215104


def projection(x):
    """raw(x) 与真实的 2Q³Re(x) 之差由导数上界控制。"""
    a, b, c, d = real_coeffs(x)
    return raw(x), (abs(b) + 4*abs(c) + 12*abs(d))*Q**2




PV = tuple(projection(v) for v in DIRECTIONS)
PH = tuple(projection(h) for h in (A, B, C, K))


def valid_directions(center, m):
    # 正三十边形每个无向法向查两个符号。
    px = [projection(rot(-k, center)) for k in range(N)]
    err = max(y for x, y in px) + m*(max(y for x, y in PV) + max(y for x, y in PH))
    for j in DIR:
        z = [px[k][0] + m*PV[(j-2*k) % 30][0] for k in range(N)]
        lo, hi = min(z), max(z)
        inside = []
        for q, (h, _) in enumerate(PH):
            radius = max(hi, -lo)
            test = m*h - radius
            if abs(test) <= err:
                y = add(center, mul(m, DIRECTIONS[j]))
                a = mul(m, (A, B, C, K)[q])
                tests = range(30)
                test = min(sign(add(a, turn(-k, y))) for k in tests)
                assert test != 0
            inside.append(test > 0)
        one, two, three, outer = inside
        yield outer and ((two and not one) or not three)


def verify():
    # 以固定宽度字节串无损储存方向和八个整数，超出范围则 pack 会报错。
    from struct import pack
    polys = chambers()
    assert len(polys) == 179026
    meet.cache_clear()
    endpoints = {}

    def record(e, p, w):
        key = pack("<b8i", e, *p)
        value = endpoints.get(key, 0) + w
        if value:
            endpoints[key] = value
        else:
            del endpoints[key]

    count = dropped = 0
    low, high = UNIT, 0
    with gzip.open(Path(__file__).parent / "weights.txt.gz", "rt", encoding="ascii") as f:
        for index, poly in enumerate(polys):
            check_cell(poly)
            coeff = list(map(int, f.readline().split()))
            assert len(coeff) == 6 and all(0 <= x < UNIT for x in coeff)
            assert sum(coeff) == UNIT
            m = len(poly)
            center = tuple(map(sum, zip(*(p for p, line in poly))))
            legal = list(valid_directions(center, m))

            assert len(legal) == 6 and sum(legal) >= 2
            for h, (k, weight) in enumerate(zip(DIR, coeff)):
                if not legal[h]:
                    assert not weight
                if not weight:
                    if legal[h]:
                        assert h not in (2, 4)
                        for p, _ in poly:
                            d = mul(1000, sub(p, LAMBDA))
                            assert sign(sub(mul((24*SCALE)**2, ONE), norm2(d))) > 0
                        dropped += 1
                    continue
                d = DIRECTIONS[k]
                count += 1
                low, high = min(weight, low), max(weight, high)
                for i, (p, (j, e, b)) in enumerate(poly):
                    start = poly[i - 1][0]
                    a = rot(-j, add(start, d))
                    z = rot(-j, add(p, d))
                    if k % 2:
                        a, z = mul(-1, a), mul(-1, z)
                    record(e, a, weight)
                    record(e, z, -weight)
                    record(e, bar(z), weight)
                    record(e, bar(a), -weight)
        assert not f.read()

    assert (count, low, high, dropped) == (786828, 5120064, 78238185814, 216)
    assert len(endpoints) == 16
    for s in (1, -1):
        for i, radius in enumerate(RADII):
            p = mul(s, product(radius, W))
            w = -UNIT if i % 2 else UNIT
            record(1, bar(p), w)
            record(1, p, -w)
    assert not endpoints
    print("源室", len(polys), "正权数", count, "分母", UNIT, "合法零权数", dropped)
    print("正分子范围", low, high, "全部源约束及目标带符号端点记录核验通过。")


if __name__ == "__main__":
    verify()
