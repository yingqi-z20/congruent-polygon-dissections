"""正十五边形 25 等分。分圆算术和切室程序改编自 odd8/fifteen40/verify.py。"""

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


# 点和网格截距均储为 SCALE 倍。c=cos(pi/15)，v=ic/sin(4pi/15)。
C = mul(-SCALE // 2, add(root(7), root(-7)))
V = ZERO
for j in range(14):
    V = sub(V, mul((SCALE//15)*(14-j), add(root(4*j+9), root(4*j+10))))
assert sub(rot(2, V), rot(-2, V)) == mul(-2, C)
assert bar(V) == mul(-1, V)
assert bar(C) == C
DIRECTIONS = tuple(rot(k, mul(s, V)) for s in (1, -1) for k in range(N))


def real_part(x):
    r = add(x, bar(x))
    assert all(a % 2 == 0 for a in r)
    return tuple(a // 2 for a in r)


def grid():
    # 每一轮偏移，包括零偏移，恰有十五种不同值。
    shifts = {real_part(z) for z in DIRECTIONS}
    assert len(shifts) == N and ZERO in shifts
    limit = mul(5*SCALE, ONE)
    s = {mul(k, C) for k in range(1, 6)}
    for _ in range(2):
        s = {x for h in s for d in shifts for x in [add(h, d)]
             if sign(add(limit, x)) >= 0 and sign(sub(limit, x)) >= 0}
    s = sorted(s, key=raw)
    assert all(sign(sub(b, a)) > 0 for a, b in zip(s, s[1:]))
    return s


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
    def band(a, b):
        mid = mul(SCALE//2, add(ONE, root(1)))
        return [(mul(a*SCALE, ONE), grid_line(8, mul(a, C))),
                (mul(b*SCALE, ONE), (0, -1, ZERO)),
                (mul(b, mid), grid_line(8, mul(b, C))),
                (mul(a, mid), (8, -1, ZERO))]
    heights = grid()
    assert len(heights) == 236
    keys = list(map(raw, heights))
    polys = [band(1, 2), band(3, 4)]
    for j in (0, *range(N-1, 0, -1)):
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


UNIT = 3221225472


def projection(x):
    """raw(x) 与真实的 2Q³Re(x) 之差由导数上界控制。"""
    a, b, c, d = real_coeffs(x)
    return raw(x), (abs(b) + 4*abs(c) + 12*abs(d))*Q**2


def valid_directions(center, m):
    # 只需最小的一项 Re(U^k x)。比较误差区间相交时，退回精确符号。
    px = [projection(rot(k, center)) for k in range(N)]
    pv = [projection(v) for v in DIRECTIONS]
    ec = projection(C)[1]
    err = max(y for x, y in px) + m*(max(y for x, y in pv) + 5*ec)
    for i, d in enumerate(DIRECTIONS):
        start = (i // N)*N
        minimum = min(px[k][0] + m*pv[start + (k+i) % N][0] for k in range(N))
        for radius in range(1, 6):
            test = minimum + m*radius*raw(C)
            if abs(test) <= err:
                z = add(center, mul(m, d))
                test = min(sign(add(rot(k, z), mul(m*radius, C))) for k in range(N))
                assert test != 0
            if test > 0:
                yield radius % 2 == 1
                break
        else:
            yield False


def verify():
    # 以固定宽度字节串无损储存方向和八个整数，超出范围则 pack 会报错。
    from struct import pack
    polys = chambers()
    assert len(polys) == 41699
    meet.cache_clear()
    endpoints = {}

    def record(e, p, w):
        key = pack("<b8i", e, *p)
        value = endpoints.get(key, 0) + w
        if value:
            endpoints[key] = value
        else:
            del endpoints[key]

    count = 0
    low, high = UNIT, 0
    with gzip.open(Path(__file__).parent / "weights.txt.gz", "rt", encoding="ascii") as f:
        for index, poly in enumerate(polys):
            check_cell(poly)
            coeff = list(map(int, f.readline().split()))
            assert len(coeff) == 30 and all(0 <= x < UNIT for x in coeff)
            assert all(sum(coeff[i::3]) == UNIT for i in range(3))
            m = len(poly)
            center = tuple(map(sum, zip(*(p for p, line in poly))))
            legal = list(valid_directions(center, m))
            assert len(legal) == 30
            for h, (d, weight) in enumerate(zip(DIRECTIONS, coeff)):
                assert bool(weight) == legal[h], (index, h)
                if not weight:
                    continue
                count += 1
                low, high = min(weight, low), max(weight, high)
                for i, (p, (j, e, b)) in enumerate(poly):
                    start = poly[i - 1][0]
                    a = rot(-j, add(start, d))
                    z = rot(-j, add(p, d))
                    if h >= N:
                        a, z = bar(z), bar(a)
                    record(e, a, weight)
                    record(e, z, -weight)
        assert not f.read()
    assert (count, low, high) == (808050, 20216783, 1813357426)
    assert len(endpoints) == 10
    for radius in range(1, 6):
        w = UNIT if radius % 2 else -UNIT
        record(1, mul(radius*SCALE, root(7)), -w)
        record(1, mul(radius*SCALE, root(8)), w)
    assert not endpoints
    print("源室", len(polys), "合法权数", count, "分母", UNIT)
    print("分子范围", low, high, "全部源约束及目标带符号端点记录核验通过。")


if __name__ == "__main__":
    verify()
