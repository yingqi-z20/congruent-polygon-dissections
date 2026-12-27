"""正十五边形 25 等分的路径证书。仅需标准库，判断全部用整数。"""

from math import isqrt
from verify import (SCALE, ONE, ZERO, C, V, DIRECTIONS, Q,
                    add, sub, mul, rot, bar, sign, raw)

# 物理坐标近似的单位为 10^-6。精确坐标仍采用 verify.py 的缩放。
M = 10**6
STEP = M // 25
ERROR = 30000
INNER = 978000
CORE = 170000


def product(x, y):
    """环 Z[U] 中相乘，不除去 SCALE。"""
    r = ZERO
    for j, c in enumerate(x):
        r = add(r, mul(c, rot(5*(j//4) + 3*(j%4), y)))
    return r


def floor_real(x, scale):
    """向下取整 Re(x)/scale，先估计再作精确比较。"""
    k = raw(x) // (2*Q**3*scale)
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
# X 的三层编号 0,1,2，Y 的正负层编号 3,4。
GRAPH = [[] for _ in range(5)]
for i, (x, y) in enumerate(COORD):
    a, b = i % 3, 3 + i // 15
    GRAPH[a].append((b, x, y, i+1))
    GRAPH[b].append((a, -x, -y, -i-1))


def zone(r2, q, error):
    """半径平方为 r2 的圆盘中心，半径 error 的整个邻域在第 q 圈。"""
    return ((not q or (q*M + error)**2 < r2)
            and r2 < ((q + 1)*INNER - error)**2)


def safe(r2, a, error):
    return any(zone(r2, q, error) for q in ((1, 3) if a < 3 else (0, 2, 4)))


def word(seq, end, displacement):
    a, p, x, y = 3, ZERO, 0, 0
    for k in seq:
        a, dx, dy, _ = next(e for e in GRAPH[a] if e[-1] == k)
        p = add(p, mul(1 if k > 0 else -1, DIRECTIONS[abs(k)-1]))
        x, y = x + dx, y + dy
        assert safe(x*x + y*y, a, 180000 + 2*len(seq))
    assert a == end and p == displacement


def local():
    assert sign(sub(mul(M, C), mul(SCALE*INNER, ONE))) > 0
    delta = V
    for _ in range(3):
        delta = sub(delta, rot(1, delta))
    size = product(delta, bar(delta))
    assert sign(sub(mul(10**6, size), mul(SCALE*SCALE*94**2, ONE))) > 0
    assert sign(sub(mul(10**6, size), mul(SCALE*SCALE*95**2, ONE))) < 0
    word((-2, 11, -9, 21, -20, 14, -4, 28, -18, 30, -22, 1), 3, delta)
    word((-3, 18, -17, 5, -6, 21, -29, 5, -13, 28, -29, 2, -1, 16), 4, ZERO)
    print("12 步平移和 14 步换层均已验证。")


def descend(x, y, a, depth):
    for b, dx, dy, _ in GRAPH[a]:
        u, v = x + dx, y + dy
        t = u*u + v*v
        if not safe(t, b, ERROR):
            continue
        if b >= 3 and t < (CORE-ERROR)**2:
            return True
        if depth > 1 and descend(u, v, b, depth-1):
            return True
    return False


def check():
    # 每格边长 0.04。半对角线再加六步舍入误差严格小于 0.03。
    assert STEP*STEP < 2*(ERROR-12)**2
    for q in range(5):
        a = 0 if q % 2 else 3
        n = 0
        for x in range(0, M*(q+1)+1, STEP):
            for y in range(0, M*(q+1)+1, STEP):
                r2 = x*x + y*y
                if r2 < ((q*INNER if q else CORE)-ERROR)**2:
                    continue
                if r2 > ((q+1)*M + ERROR)**2:
                    continue
                if q:
                    ok = any(zone((x+dx)**2 + (y+dy)**2, q-1, ERROR)
                             for _, dx, dy, _ in GRAPH[a])
                else:
                    ok = any(descend(x, y, a, length) for length in (2, 4, 6))
                assert ok, (q, x, y)
                n += 1
        print("圈号", q, "检验格心数", n)


if __name__ == "__main__":
    local()
    check()
