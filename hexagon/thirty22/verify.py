"""正三十边形 22 等分。分圆算术和切室程序改编自 odd8/fifteen40/verify.py。"""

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
D = sub(add(rot(1, UNIT_COORD), rot(-1, UNIT_COORD)), UNIT_COORD)
A = half(mul(3, D))
B = mul(4, D)
K = half(mul(11, D))
assert mul(11, add(sub(norm2(A), norm2(B)), norm2(K))) == mul(6, norm2(K))
SHIFT = add(ONE, V)
# P30 的右边端点是 h W 和 h bar(W)，W=2V/(1+V)。
acc = ZERO
for i in range(14):
    acc = add(acc, mul(2*(14-i), turn(16*i+1, ONE)))
assert all(x % 15 == 0 for x in acc)
W = tuple(x//15 for x in acc)
assert product(W, add(ONE, V)) == mul(2, V)
assert add(W, bar(W)) == mul(2, ONE)
assert sign(sub(mul(SCALE*SCALE, ONE), norm2(sub(W, ONE)))) > 0
assert sign(sub(norm2(B), norm2(product(A, W)))) > 0
assert sign(sub(norm2(K), norm2(product(B, W)))) > 0
RADII = (A, B, K)
assert all(sign(sub(v, u)) > 0 for u, v in zip((ZERO, A, B), RADII))
DIRECTIONS = tuple(turn(j-j//30, mul(SCALE, SHIFT)) for j in range(60))
DIR = tuple(range(0, 30, 5)) + tuple(range(33, 60, 5))
INVERSE = bar(half(W))
assert product(INVERSE, SHIFT) == ONE
# 单位位移坐标，即原坐标除以 1+V。下列三个中心放大 1000 倍。
r = sub(turn(12, ONE), turn(15, ONE))
z = ZERO
for j in range(14):
    z = add(z, mul(14-j, turn(-8*j, r)))
assert all(x % 15 == 0 for x in z)
LAMBDA = tuple(x//15 for x in z)
assert sub(LAMBDA, turn(-8, LAMBDA)) == r
CENTERS = (mul(1000, LAMBDA), sub(mul(2823, V), mul(772, ONE)),
           sub(mul(3145, V), mul(1154, ONE)))
LENGTHS = [370, 224, 370, 386, 386]


def grid():
    with open(Path(__file__).parent / "grid.txt", encoding="ascii") as f:
        result = [[tuple(map(int, f.readline().split())) for _ in range(n)] for n in LENGTHS]
        assert not f.read()
    for a in result:
        assert all(len(h) == 8 and h == bar(h) for h in a)
        assert all(sign(sub(v, u)) > 0 for u, v in zip(a, a[1:]))
        assert a == [mul(-1, h) for h in a[::-1]]
    assert all(a == result[(-i-3) % 5] for i, a in enumerate(result))
    # 可能经过源区的目标边的反平移。
    S = list(map(set, result))
    for k in range(15):
        for j in DIR:
            z = real_part(rot(-k, DIRECTIONS[j]))
            for t in (A, B, mul(-1, A), mul(-1, B)):
                h = add(t, z)
                if sign(sub(norm2(K), norm2(h))) >= 0:
                    assert h in S[-2*k % 5]
    return result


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
        return [(ZERO, (2, -1, ZERO)), (turn(1, w), (12, 1, ZERO)),
                (turn(2, w), grid_line(1, mul(-1, h))),
                (turn(3, w), grid_line(9, h)),
                (turn(4, h), grid_line(2, mul(-1, h)))]
    polys, poly = [sector(A)], sector(K)
    for j, h in ((1, mul(-1, B)), (9, B), (2, mul(-1, B))):
        left, right = cut(poly, j, h)
        poly, ring = (left, right) if j == 9 else (right, left)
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


UNIT = 1030792151040000


def projection(x):
    """raw(x) 与真实的 2Q³Re(x) 之差由导数上界控制。"""
    a, b, c, d = real_coeffs(x)
    return raw(x), (abs(b) + 4*abs(c) + 12*abs(d))*Q**2




PV = tuple(projection(v) for v in DIRECTIONS)
PH = tuple(projection(h) for h in (A, B))


def valid_directions(center, m):
    # 正三十边形须查相反的两种法向。
    px = [projection(rot(-k, center)) for k in range(N)]
    err = max(y for x, y in px) + m*(max(y for x, y in PV) + max(y for x, y in PH))
    for j in DIR:
        z = [px[k][0] + m*PV[(j-j//30-2*k) % 30][0] for k in range(N)]
        lo, hi = min(z), max(z)
        inside = []
        for q, (h, _) in enumerate(PH):
            radius = max(hi, -lo)
            test = m*h - radius
            if abs(test) <= err:
                y = add(center, mul(m, DIRECTIONS[j]))
                a = mul(m, (A, B)[q])
                tests = range(30)
                test = min(sign(add(a, turn(-k, y))) for k in tests)
                assert test != 0
            inside.append(test > 0)
        one, two = inside
        yield two and not one


def classify(poly, k, weight):
    """核查满权边和合法零权边的范围。距离改用单位位移坐标。"""
    points = [mul(1000, product(INVERSE, p)) for p, edge in poly]

    def near(j):
        center = mul(SCALE, CENTERS[j])
        bound = mul((SCALE*24)**2, ONE)
        return all(sign(sub(bound, norm2(sub(p, center)))) > 0 for p in points)

    if near(1) or near(2):
        return 1
    assert not weight
    if near(0):
        assert k not in (15, 20)
        return 0

    def outside(pts, r):
        bound = mul((SCALE*r)**2, ONE)
        return all(sign(sub(product(a, bar(b)), bound)) > 0 for a in pts for b in pts)

    v = mul(1000, product(INVERSE, DIRECTIONS[k]))
    tgt = [add(p, v) for p in points]
    if outside(tgt, 1640):
        return 2
    assert k == 58 and outside(tgt, 1200) and outside(points, 350)
    assert all(sign(sub(mul((SCALE*440)**2, ONE), norm2(p))) > 0 for p in points)
    return 3


def verify():
    from struct import pack
    polys = chambers()
    print("源室", len(polys), flush=True)
    assert len(polys) == 330612
    meet.cache_clear()
    endpoints = {}

    def record(e, p, w):
        # 以 p 的第一个非零整数的符号决定 p 和 -p 的代表。
        if next((a for a in p if a), 1) < 0:
            p = mul(-1, p)
        key = pack("<b8i", e, *p)
        value = endpoints.get(key, 0) + w
        if value:
            endpoints[key] = value
        else:
            del endpoints[key]

    count = dropped = full = 0
    kinds = [0]*4
    low, high = UNIT, 0
    with gzip.open(Path(__file__).parent / "weights.txt.gz", "rt", encoding="ascii") as f:
        for index, poly in enumerate(polys):
            check_cell(poly)
            coeff = list(map(int, f.readline().split()))
            assert len(coeff) == 12 and all(0 <= x <= UNIT for x in coeff)
            assert sum(coeff) == UNIT
            m = len(poly)
            center = tuple(map(sum, zip(*(p for p, line in poly))))
            legal = list(valid_directions(center, m))
            assert len(legal) == 12
            for h, (k, weight) in enumerate(zip(DIR, coeff)):
                if not legal[h]:
                    assert not weight
                    continue
                if weight == UNIT:
                    assert classify(poly, k, weight) == 1
                    full += 1
                elif not weight:
                    kinds[classify(poly, k, weight)] += 1
                    dropped += 1
                    continue
                d = DIRECTIONS[k]
                count += 1
                low, high = min(weight, low), max(weight, high)
                for i, (p, (j, e, b)) in enumerate(poly):
                    start = poly[i - 1][0]
                    a = rot(-j, add(start, d))
                    z = rot(-j, add(p, d))
                    c = 2*j-k
                    if k >= 30:
                        a, z = bar(z), bar(a)
                        c = -c
                    tag = e*(1+c%3)
                    record(tag, a, weight)
                    record(tag, z, -weight)
            if index and index % 50000 == 0:
                print("已检查", index, "室，暂存端点", len(endpoints), flush=True)
        assert not f.read()
    print("正权数", count, "分母", UNIT, "合法零权数", dropped, "分类", kinds, "满权数", full)
    print("正分子范围", low, high, "端点数", len(endpoints))
    assert (count, dropped, full) == (1789184, 5468, 176)
    assert (low, high) == (8974543901, UNIT)
    assert len(endpoints) == 12
    for i, radius in enumerate((A, B)):
        p = product(radius, W)
        for tag in range(1, 4):
            w = -UNIT if i % 2 else UNIT
            record(tag, bar(p), w)
            record(tag, p, -w)
    assert not endpoints
    print("全部源约束、例外范围及目标带符号端点记录核验通过。")


if __name__ == "__main__":
    verify()
