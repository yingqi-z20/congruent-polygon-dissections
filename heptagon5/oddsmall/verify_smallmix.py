"""定理 24 的两种有限检验。Python 3.10+，仅标准库。"""

from functools import cache
from math import gcd

if not __debug__:
    raise RuntimeError("请启用断言")


def bits(v):
    """按升序返回整数 v 中所有取一位的下标。"""
    while v:
        bit = v & -v
        yield bit.bit_length()-1
        v -= bit


class Orbit:
    def __init__(self, h, a, b):
        self.h = h
        self.cols = []
        for s in (0, 1):
            for k in range(h):
                j = (k + (1-2*s)*a) % h
                l = (k + (1-2*s)*b) % h
                self.cols.append((1 << (s*h+j)) | (1 << (s*h+l)) | (1 << ((1-s)*h+k)))
        self.rows = [sum(1 << i for i, c in enumerate(self.cols) if c >> r & 1)
                     for r in range(2*h)]
        self.bans = [sum(1 << i for i, c in enumerate(self.cols) if c & d)
                     for d in self.cols]
        assert all(v.bit_count() == 3 for v in self.cols+self.rows)

    def solutions(self, forbidden, plus=False):
        """只枚举根所在的连通部分。plus 为真时强制第零个正列。"""
        h = self.h
        mask = (1 << h)-1
        blocked = sum(1 << k for k in forbidden)
        forbidden_rows = blocked | (blocked << h)
        choices = sum(1 << i for i, col in enumerate(self.cols) if not col & forbidden_rows)

        def visit(used, possible, selected):
            pending = (1 | (1 << h) | (used >> h) | ((used & mask) << h)) & ~used
            if not pending:
                yield (tuple(bits(selected & mask)), tuple(bits(selected >> h)),
                       tuple(bits(used & mask)))
                return
            width = 4
            for r in bits(pending):
                available = self.rows[r] & possible
                count = available.bit_count()
                if not count:
                    return
                if count < width:
                    best = available
                    width = count
                    if count == 1:
                        break
            for i in bits(best):
                yield from visit(used | self.cols[i], possible & ~self.bans[i],
                                 selected | (1 << i))

        if not plus:
            yield from visit(0, choices, 0)
        elif choices & 1:
            yield from visit(self.cols[0], choices & ~self.bans[0], 1)


def directions(h):
    """角度用整周的 h 分之一，不作单位群变换。"""
    for a in range(1, h):
        for b in range(a+1, h-a):
            if a*b % 6 != 5 or gcd(a, b, h) != 1:
                continue
            if 3*(a-b) % h:
                yield a, b


def orbit_check(h):
    right = []
    left = []
    for a, b in directions(h):
        A = Orbit(h, a, b)
        symmetric = list(A.solutions(k for k in range(1, h) if 7*min(k, h-k) < h))
        if symmetric:
            assert len(symmetric) == 1
            Q = symmetric[0][0]
            right.append((a, b, Q))
        one_sided = list(A.solutions(k for k in range(1, h) if 7*k < 2*h))
        if one_sided:
            assert all(S[-1] == h-1 for P, M, S in one_sided)
            top = max(S[1] for P, M, S in one_sided)
            assert 42*top <= 19*h
            if symmetric:
                assert 7*top < 3*h
            left.append((a, b, len(one_sided), top))
    print(h, len(list(directions(h))), "right", right, "left", left)
    return right


def sector_check(h, a, b, Q):
    A = Orbit(h, a, b)
    r = 14*h

    def dist(t, period=r):
        return min(t % period, (-t) % period)

    # 角度先按 14h 倍放大。每个标签 j 提供两条支撑线。
    supports = {j: [(s*h-14*j) % r for s in (-1, 1)] for j in range(h)}
    normals = {j: [v for v in vs if any(dist(v-14*k) <= h for k in Q)]
               for j, vs in supports.items()}

    @cache
    def candidates(banned):
        return list(A.solutions(banned, plus=True))

    def survives(i, P, S):
        # 候选扇区中心位于 (i,i+1)。方向角检查用 56h 为整周。
        if len(P) < 2:
            return True
        lo = 4*i + 4*h - 28*P[1]
        hi = 4*(i+1) + 24*h - 28*P[-1]
        if lo > hi:
            return False
        seen = [56*k for k in Q if dist(2*i+1-28*k, 2*r) < 2*h]
        if not seen:
            return True
        other = [4*v for j in S for v in supports[j]]
        for t in range(lo, hi+1):
            if max(dist(t-u, 4*r) for u in seen) < min(dist(t-v, 4*r) for v in other):
                return True
        return False

    good = set()
    for i in range(r):
        banned = tuple(j for j, vs in normals.items()
                       if any(dist(2*i+1-2*v, 2*r) < 2*h for v in vs))
        if any(survives(i, P, S) for P, M, S in candidates(banned)):
            good.add(i)
    triples = {i for i in good if (i+2*h) % r in good and (i+4*h) % r in good}
    assert not triples
    print(h, (a, b), "sectors", len(good), "triples", len(triples))


if __name__ == "__main__":
    for h in (18, 24, 30, 36, 42):
        for a, b, Q in orbit_check(h):
            sector_check(h, a, b, Q)
