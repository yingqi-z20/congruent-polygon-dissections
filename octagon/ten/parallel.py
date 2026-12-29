"""两列投影全为零时，枚举 3+2 平行线上的整数坐标。"""
from math import gcd


def count_bound(a, b, l):
    # 五次根给出四个根，双点组内部抵消至多给出两个。
    total = 3
    for d in (a, b, b-a):
        h = gcd(d, l)
        if d//h % 3 == 0 and l//h % 2 == 0:
            total += h
    for sign in (-1, 1):
        t = -a+sign*l
        h = gcd(b-a, t)
        if (b-a)//h % 2 == 0 and (b-a)//h % 3 and (t+b-a)//h % 3 == 0:
            total += h
    return total


def check():
    if not __debug__:
        raise RuntimeError("请开启断言")
    rows = []
    for b in range(3, 181, 2):
        for a in range(1, b, 2):
            for l in range(2, b, 2):
                if gcd(a,b,l) != 1:
                    continue
                if not any(len({0, a % 5, b % 5, t, (t+l) % 5}) == 5 for t in range(5)):
                    continue
                if count_bound(a,b,l) >= b:
                    rows.append((a,b,l))
    assert rows == [(1,3,2), (1,7,4)]
    print("三点中单独变号者移至 0，(a,b,l) 且 l < b", rows)


if __name__ == "__main__":
    check()
