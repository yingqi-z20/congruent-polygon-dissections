"""四点有理共线时的有限枚举，所有等式和多项式运算均为整数。"""
from itertools import combinations
from math import gcd

if not __debug__:
    raise RuntimeError("请启用断言")


def bound(t):
    # 只算消去一对之后可能出现的根数上界，重叠时不去重。
    total = 2
    for a, b, c in combinations(t, 3):
        d = gcd(b-a, c-a)
        if len({0, (b-a)//d % 3, (c-a)//d % 3}) == 3:
            total += d
    for i in (1, 2, 3):
        x = t[i]
        a, b = [t[j] for j in (1, 2, 3) if j != i]
        y = b-a
        d = gcd(x, y)
        if (x//d % 3 == 0 and y//d % 2 == 0) or (y//d % 3 == 0 and x//d % 2 == 0):
            total += d
    return total


def monic(t, mask):
    d = t[-1]
    values = [0]*(2*d+1)
    values[d] = -1
    for i, a in enumerate(t):
        for j, b in enumerate(t):
            values[d+a-b] += 1 - 2*(((mask >> i) ^ (mask >> j)) & 1)
    return [v*values[-1] for v in values]


def divide(a, b):
    assert b[-1] == 1
    rem = list(a)
    q = [0]*(len(a)-len(b)+1)
    while len(rem) >= len(b):
        k = len(rem)-len(b)
        q[k] = rem[-1]
        for j, v in enumerate(b):
            rem[k+j] -= q[k]*v
        rem.pop()
    return q, rem


def factors(t, mask):
    # phi(n)^2 >= n/2。改用 phi(n) <= deg 的保守上限。
    a = monic(t, mask)
    d = len(a)-1
    fac = []
    for n in range(1, 2*d*d+1):
        if a == [1]:
            return fac
        if n not in CYC:
            f = [-1]+[0]*(n-1)+[1]
            for j in range(1, n):
                if n % j == 0:
                    f, r = divide(f, CYC[j])
                    assert not any(r)
            CYC[n] = f
        q, r = divide(a, CYC[n])
        if not any(r):
            a = q
            fac.append(n)
    return fac if a == [1] else None


CYC = {}


def check():
    found = {}
    passed = 0
    for d in range(3, 181):
        for a, b in combinations(range(1, d), 2):
            if a+b > d or gcd(a, b, d) > 1:
                continue
            t = (0, a, b, d)
            if len({v % 5 for v in t}) < 4 or bound(t) < d:
                continue
            passed += 1
            data = {m: f for m in range(8) if (f := factors(t, m))}
            if t == (0, 1, 4, 8):
                # 仅计根数上界时漏掉的重根。
                u, r = divide(monic(t, 0), CYC[12])
                assert not any(r) and not any(divide(u, CYC[12])[1])
            if 0 in data:
                found[t] = list(data)
                print(t, data)
    print("通过计数界的组数", passed)
    assert found == {(0,1,2,3): [0,5], (0,1,2,4): [0,2], (0,2,3,6): [0,4],
                     (0,1,4,7): [0,5]}


if __name__ == "__main__":
    check()
