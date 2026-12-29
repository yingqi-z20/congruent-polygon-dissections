"""两列投影定理的算术表。只需 Python 3.10 以上的标准库。"""
from collections import Counter
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("请启用断言")


def order(i):
    return 60 // gcd(60, i)


def accepted(j, x, y):
    if j == 3:
        return {order(x), order(y)} == {2, 3}
    a, b = order(x), order(y+30)
    return ((a == b == 5 and x % 60 not in ((y+30) % 60, (30-y) % 60))
            or {a, b} in ({2, 6}, {3, 4}))


def monomial(x):
    # 在 60 次单位根的幂基上另算一遍，约去 Phi_60。
    v = [0]*60
    v[x % 60] = 1
    for i in range(59, 15, -1):
        for k, a in ((2, -1), (6, 1), (8, 1), (10, 1), (14, -1), (16, -1)):
            v[i-k] += a*v[i]
    return tuple(v[:16])


ROOTS = [monomial(k) for k in range(60)]


def vanishes(*terms):
    return not any(sum(c*ROOTS[k % 60][i] for c, k in terms) for i in range(16))


def table(j):
    pts = []
    for x, y in product(range(60), repeat=2):
        sign = 1 if j == 3 else -1
        ok = vanishes((j,0), (1,x), (1,-x), (sign,y), (sign,-y))
        assert ok == accepted(j, x, y)
        if ok:
            pts.append((x, y))
    assert len(pts) == (4 if j == 3 else 20)
    ans = []
    for m, n in product(range(11), repeat=2):
        if gcd(m, n) != 1:
            continue
        c = Counter()
        for x, y in pts:
            double = (m == 0 and y % 30 == 0) or (n == 0 and x % 30 == 0)
            zero = vanishes((m,x), (-m,-x), (sign*n,y), (-sign*n,-y))
            assert double == zero
            if zero:
                assert not vanishes((m*m,x), (m*m,-x), (sign*n*n,y), (sign*n*n,-y))
            c[(n*x-m*y) % 60] += 1+double
        good = {a for a, v in c.items() if v >= 2*max(m,n)}
        if m == n:
            good.add(30 if j == 3 else 0)
        for e in range(1, len(good)+1):
            for parity in (0, 1):
                if e % 2 == parity == 0:
                    continue
                if sum((e*t-30*parity) % 60 == 0 for t in good) == e:
                    ans.append((m, n, e, parity))
    return ans


def check():
    a = table(3)
    b = table(1)
    assert a == [(0,1,1,1), (1,0,1,1), (1,1,1,1), (1,1,3,1)]
    assert b == [(0,1,1,1), (0,1,2,1), (0,1,3,1),
                 (1,0,1,0), (1,0,2,1), (1,0,3,0),
                 (1,1,1,0), (1,2,1,1), (1,3,1,1),
                 (2,1,1,0), (2,3,1,1), (3,1,1,1),
                 (3,2,1,0), (3,4,1,1), (4,3,1,0)]
    for j, entries in [(3, a), (1, b)]:
        print("j =", j, "符合计数的 (m,n,e,k mod 2) 共", len(entries), "行")
        for row in entries:
            print(*row)


if __name__ == "__main__":
    check()
