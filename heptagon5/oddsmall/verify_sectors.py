"""定理 29。联合检验同一份接触的两或三个连续母图顶点。Python 3.10+。"""

from fractions import Fraction

from verify_negative import clip, cross, dot, neg
from verify_positive import HALF, FIFTH, SIXTH, Query, markers


SCALE = 210


def angle(line, pair):
    """返回 (a,b)，使 210*(i*x+j*y) = a*x+b。"""
    i, j = pair
    if line == HALF:
        return (i-j)*SCALE, 105*j
    if line == FIFTH[4]:
        return i*SCALE+42*j, 168*j
    assert line == SIXTH
    return i*SCALE, 175*j


class Sectors:
    def __init__(self, line, M):
        self.line, self.M = line, M
        if line == HALF:
            self.lo, self.hi = Fraction(1, 7), Fraction(1, 6)
            self.radius = 10
            assert M == 3
        else:
            self.lo = Fraction(0)
            self.hi = Fraction(1, 21 if line == FIFTH[4] else 42)
            self.radius = 2
        A = self.G = Query(self.radius, line)
        self.angles = [angle(line, p) for p in A.xy]
        self.roots = [angle(line, p) for p in markers(line)]
        self.c = len(A.cols)
        self.r = len(A.rows)
        self.columns, self.base = [], []
        for g in range(M):
            self.base.extend(x << (g*self.c) for x in A.ban)
            self.columns.extend((v << (g*self.r), p << (g*self.r)) for v, p, _ in A.cols)
        self.calls = self.cells = self.pmax = 0

    def breaks(self):
        """先在 x 轴做一次剖分，使仅涉及 x 的条件各有固定真值。"""
        lo, hi = self.lo, self.hi
        pts = {lo, hi}

        def cut(a, b, t):
            if not a:
                return
            c = (a*lo+b-t)//SCALE
            d = (a*hi+b-t)//SCALE
            for n in range(min(c, d), max(c, d)+1):
                x = Fraction(n*SCALE+t-b, a)
                if lo < x < hi:
                    pts.add(x)

        for i, (a, b) in enumerate(self.angles[:self.c//2]):
            for t in (0, -15, 15):
                cut(a, b, t)
            for c, d in self.angles[:i]:
                for t in (-150, 150):
                    cut(a-c, b-d, t)
        for a, b in self.angles:
            for c, d in self.roots:
                for t in (-30, 0, 30):
                    cut(a+c, b+d, t)
        return sorted(pts)

    def setup(self, xl, xr):
        self.single = xl == xr
        x = (xl+xr)/2
        self.masks = self.base.copy()
        self.plausible = (1 << len(self.columns))-1
        self.scans = []
        self.support = []
        M = self.M
        L = SCALE
        if M == 2:
            # Y 接触第一对互为共轭的顶点时，另两个法向中心为 -1/7-x、1/7-y。
            a, b = angle(self.line, (0, 1))
            for g in range(2):
                self.support.extend([(L, L, 30*(g+1)), (a, L, b+30*(g-1))])
        val = [(a*x+b) % L for a, b in self.angles]
        for k, (a, b) in enumerate(self.angles):
            for g in range(M):
                # 若角位违反一条支撑线条件，便禁止与此角位关联的全部列。
                incident = (~self.G.deletes[k]) << (g*self.c)
                if any((val[k]+u*x+v) % L <= 30 for u, v in self.roots):
                    self.scans.append((incident, 0, (a, L, b+30*g), 0, 30))
                if any((-val[k]-u*x-v) % L <= 30 for u, v in self.roots):
                    self.scans.append((incident, 0, (a, L, b+30*g), -30, 0))
                if 2*k >= self.c:
                    continue
                # 负列的反射法向弧条件。两枚顶点可以相同。
                for f in range(g+1):
                    i = g*self.c+2*k+1
                    j = f*self.c+2*k+1
                    self.scans.append((1 << i, 1 << j if i != j else 0,
                                       (a, 2*L, b+30*(g+f)), -30, 30))
                # 正列的弦方向条件。
                i = g*self.c+2*k
                if not val[k]:
                    continue
                if M == 3 and ((g == 0 and val[k] < 15) or (g == 2 and val[k] > L-15)):
                    self.plausible &= ~(1 << i)
                for l, w in enumerate(val[:k]):
                    if w and abs(val[k]-w) > 150:
                        j = g*self.c+2*l
                        self.masks[i] |= 1 << j
                        self.masks[j] |= 1 << i
        V = tuple(dict.fromkeys((a.numerator, t*a.denominator, a.denominator)
                                for a, t in ((xl, 0), (xl, 1), (xr, 1), (xr, 0))))
        if self.line == HALF:
            V = clip(clip(V, (-28, 14, -1)), (-7, -7, 4))
        self.solve(V)

    @staticmethod
    def test(V, r, left, right):
        """检查 r 模 210 是否落入给定禁区。端点处违反非共振条件。"""
        a, b, c = r
        lo = min(dot(p, r)//p[2] for p in V)
        hi = max(-((-dot(p, r))//p[2]) for p in V)
        m = lo-(lo-left) % SCALE
        if hi <= m+right-left:
            return True
        if lo < m+right-left:
            return a, b, c-m-right+left
        if hi <= m+SCALE:
            return False
        return a, b, c-m-SCALE

    def solve(self, V):
        if len(V) < 2:
            return
        if not self.single and (len(V) < 3 or all(dot(p, cross(*V[:2])) == 0 for p in V)):
            return
        self.cells += 1
        bans = self.masks.copy()
        possible = self.plausible
        unknown = []
        for r in self.support:
            result = self.test(V, r, -30, 30)
            if result is True:
                return
            if result:
                unknown.append((0, 0, result))
        for a, b, r, left, right in self.scans:
            if not possible & a or b and not possible & b:
                continue
            result = self.test(V, r, left, right)
            if result is True:
                if b:
                    bans[a.bit_length()-1] |= b
                    bans[b.bit_length()-1] |= a
                else:
                    possible &= ~a
            elif result:
                unknown.append((a, b, result))

        q = 0

        def visit(used, pending, possible, chosen):
            nonlocal q
            q += 1
            if q > 5000:
                return -1
            if not pending:
                return chosen
            width = 4
            left = pending
            while left:
                bit = left & -left
                left -= bit
                g, i = divmod(bit.bit_length()-1, self.r)
                options = (self.G.rows[i] << (g*self.c)) & possible
                n = options.bit_count()
                if not n:
                    return 0
                if n < width:
                    best, width = options, n
                    if n == 1:
                        break
            while best:
                bit = best & -best
                best -= bit
                i = bit.bit_length()-1
                v, t = self.columns[i]
                out = visit(used | v, (pending | t) & ~(used | v),
                            possible & ~bans[i], chosen | bit)
                if out:
                    return out
            return 0

        u = t0 = z = 0
        for g in range(self.M):
            i = g*self.c
            v, b = self.columns[i]
            u |= v
            t0 |= b
            z |= 1 << i
            if not possible >> i & 1:
                return
            possible &= ~bans[i]
        chosen = visit(u, t0 & ~u, possible, z)
        self.calls += q
        self.pmax = max(self.pmax, q)
        if not chosen:
            return
        for a, b, r in unknown:
            if (not a or chosen & a) and (not b or chosen & b):
                self.solve(clip(V, r))
                self.solve(clip(V, neg(r)))
                return
        raise RuntimeError(("unresolved", self.line, self.M, V))

    def run(self):
        pts = self.breaks()
        for i, x in enumerate(pts[:-1]):
            self.setup(x, pts[i+1])
            if i:
                self.setup(x, x)
        print(self.line, self.M, self.radius, len(pts), self.cells, self.calls,
              self.pmax, flush=True)


if __name__ == "__main__":
    Sectors(HALF, 3).run()
    for line in (FIFTH[4], SIXTH):
        for number in (2, 3):
            Sectors(line, number).run()

