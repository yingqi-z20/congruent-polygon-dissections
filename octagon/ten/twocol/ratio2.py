"""倍和定理的有限表，见倍和.md。只用标准库。"""
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from projection import table, vanishes

if not __debug__:
    raise RuntimeError("请保留断言")

# (m,n,e,k mod 2,符号) -> (u,l) 的六十次根指数。
witnesses = {
    (0, 1, 2, 1, 1): (45, 50),
    (1, 0, 2, 1, 1): (40, 45),
    (1, 3, 1, 1, -1): (50, 0),
    (3, 1, 1, 1, -1): (30, 40),
    (1, 0, 1, 0, 1): (50, 0),
    (2, 1, 1, 0, -1): (48, 54),
    (3, 2, 1, 0, -1): (45, 50),
    (4, 3, 1, 0, -1): (40, 45),
}


def rows():
    T = table(1)
    for p, q in ((1, 3), (1, -3), (3, 1), (3, -1)):
        for m, n, e, odd in T:
            for sign in ((1, -1) if m*n else (1,)):
                j = n+sign*m
                if not j:
                    continue
                k = Fraction(-j*(q-p)*e, p+q)
                if k.denominator != 1 or k % 2 != odd or gcd(int(k), e) != 1:
                    continue
                k = int(k)
                assert (j*e+k)*(-j*e+k) != 0
                # (k-je)a+(k+je)b=sign*m*e
                a, b = ((0, Fraction(sign*m*e, k+j*e)) if p == 1 else
                        (Fraction(sign*m*e, k-j*e), 0))
                if int(a) == a and int(b) == b:
                    yield (p, q, int(a), int(b)), (m, n, e, odd, sign)


def check():
    counts = Counter(key for _, key in rows())
    assert counts == {key: 2 for key in witnesses}
    for key, (u, l) in witnesses.items():
        m, n, e, odd, sign = key
        assert (e*(n*u+sign*m*l)-30*odd) % 60 == 0
        assert vanishes((1, 0), (1, u), (1, -u), (-1, l), (-1, -l))
        # (2-a-1/a)(2+l+1/l)，其中 a=(u/l)^3。
        t = 3*(u-l)
        terms = [(i*j, r+s) for i, r in ((2,0), (-1,t), (-1,-t))
                 for j, s in ((2,0), (1,l), (1,-l))]
        if (u, l) == (48, 54):
            # 5+2 sqrt(5)，sqrt(5) = 1+2(zeta_5+1/zeta_5)
            assert vanishes(*terms, (-7,0), (-4,12), (-4,-12))
        else:
            expected = {(45,50): 6, (40,45): 4, (30,40): 4, (50,0): 16}
            assert vanishes(*terms, (-expected[u,l],0))
        if (u, l) == (40, 45):
            r = u-l
            # -(u*t+t^2) = (-1+i)(1+u)，t=u/l。
            assert vanishes((-1,u+r), (-1,2*r), (1,0), (1,u), (-1,15), (-1,15+u))
        print(key, (u, l), counts[key])
    print("倍和混合配对，共", sum(counts.values()), "个整参数行")


if __name__ == "__main__":
    check()
