"""正二十四边形 30 等分的路径证书。仅需标准库，判断全部用整数。"""

from field24 import (SCALE, ONE, ZERO, U, V, DIRECTIONS,
                     add, sub, scale, rot, sign, norm2)

M = 10**6
STEP = M // 25
ERROR = 30000
INNER = 991000
CORE = 120000


def floor_real(p):
    """向下取整百万倍缩放后的实际坐标。"""
    lo, hi = -3*M, 3*M
    u = scale(p, M)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if sign(sub(u, scale(ONE, SCALE*mid))) >= 0:
            lo = mid
        else:
            hi = mid
    assert sign(sub(u, scale(ONE, SCALE*lo))) >= 0
    assert sign(sub(u, scale(ONE, SCALE*hi))) < 0
    return lo


# X 的四层编号 0,1,2,3，Y 编号 4。
GRAPH = [[] for _ in range(5)]
for i, p in enumerate(DIRECTIONS):
    x, y = floor_real(p), floor_real(rot(p, -6))
    a, b = i % 4, 4
    GRAPH[a].append((b, x, y, i+1))
    GRAPH[b].append((a, -x, -y, -i-1))


def zone(r2, q, error):
    lo, hi = [(0, 2), (2, 3), (3, 5)][q]
    return ((not lo or (lo*M + error)**2 < r2)
            and r2 < (hi*INNER - error)**2)


def safe(r2, a, error):
    if a < 4:
        return zone(r2, 1, error)
    return zone(r2, 0, error) or zone(r2, 2, error)


def local():
    # |1+U| / 2 = cos(pi/24)
    assert sign(sub(scale(norm2(add(ONE, U[1])), M*M),
                    scale(ONE, 4*INNER**2))) > 0
    delta = V
    for _ in range(3):
        delta = sub(delta, rot(delta, 1))
    size = norm2(delta)
    assert sign(sub(scale(size, 10**6), scale(ONE, SCALE*SCALE*37**2))) > 0
    assert sign(sub(scale(size, 10**6), scale(ONE, SCALE*SCALE*38**2))) < 0
    seq = (-2, 10, -15, 23, -24, 20, -9, 5, -15, 7, -2, 18)
    a, p, x, y = 4, ZERO, 0, 0
    for k in seq:
        a, dx, dy, _ = next(e for e in GRAPH[a] if e[-1] == k)
        p = add(p, scale(DIRECTIONS[abs(k)-1], 1 if k > 0 else -1))
        x, y = x + dx, y + dy
        assert safe(x*x + y*y, a, CORE + 2*len(seq))
    assert a == 4 and p == delta
    print("12 步平移已验证。")


def descend(x, y, a, depth):
    for b, dx, dy, _ in GRAPH[a]:
        u, v = x + dx, y + dy
        t = u*u + v*v
        if not safe(t, b, ERROR):
            continue
        if b == 4 and t < (CORE-ERROR)**2:
            return True
        if depth > 1 and descend(u, v, b, depth-1):
            return True
    return False


def check():
    assert STEP*STEP < 2*(ERROR-16)**2
    for q, (lo, hi) in enumerate(((0, 2), (2, 3), (3, 5))):
        a = 0 if q == 1 else 4
        n = 0
        for x in range(0, M*hi + 1, STEP):
            for y in range(0, M*hi + 1, STEP):
                r2 = x*x + y*y
                if r2 < ((lo*INNER if lo else CORE)-ERROR)**2:
                    continue
                if r2 > (hi*M + ERROR)**2:
                    continue
                if q:
                    ok = any(zone((x+dx)**2 + (y+dy)**2, q-1, ERROR)
                             for _, dx, dy, _ in GRAPH[a])
                else:
                    ok = any(descend(x, y, a, length) for length in (2, 4, 6, 8))
                assert ok, (q, x, y)
                n += 1
        print("圈号", q, "检验格心数", n)


if __name__ == "__main__":
    local()
    check()
