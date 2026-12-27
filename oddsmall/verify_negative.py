"""定理 27 的有理角度区域与二值赋值检验。Python 3.10+，仅标准库。"""

from math import gcd


if not __debug__:
    raise RuntimeError("请启用断言")


# 顶点 (x,y,h) 表示 (x/h,y/h)，h>0。
# 约束 (a,b,c) 表示 a*x+b*y+c*h >= 0。
def canonical(p):
    d = gcd(*p)
    assert d
    return tuple(i//d for i in p)


def neg(p):
    return tuple(-i for i in p)


def dot(p, r):
    return p[0]*r[0]+p[1]*r[1]+p[2]*r[2]


def cross(p, q):
    x, y, z = p
    a, b, c = q
    return canonical((y*c-z*b, z*a-x*c, x*b-y*a))


def clip(V, r):
    """按边界顺序裁剪，结果可以是线段或孤立点。"""
    if not V:
        return ()
    out = []
    q, b = V[-1], dot(V[-1], r)
    for p in V:
        a = dot(p, r)
        if a*b < 0:
            out.append(canonical(tuple(abs(a)*u+abs(b)*v for u, v in zip(q, p))))
        if a >= 0:
            out.append(p)
        q, b = p, a
    return tuple(dict.fromkeys(out))


def valid(V, strict, half):
    if not V or any(all(dot(p, r) == 0 for p in V) for r in strict):
        return False
    if len(V) == 1:
        x, y, h = V[0]
        return (h % 6 == 0 and x*y % 6 == 5 and h > 42 and 3*(x-y) % h != 0
                and (half or 2*x+2*y != h))
    a, b, c = cross(*V[:2])
    if any(a*x+b*y+c*h for x, y, h in V):
        return True
    if (a-b) % 6:
        return False
    if (a, b, c) < (0, 0, 0):
        a, b, c = -a, -b, -c
    return ((a, b, c) not in ((3, -3, 1), (3, -3, 2))
            and (half or (a, b, c) != (2, 2, -1)))


class Local:
    """根为角度零。通常在整数格上运算，半周情形在 Z × Z/2Z 上运算。"""

    def __init__(self, R, half=False):
        self.half = half

        def label(i, j):
            return (i-j, j % 2) if half else (i, j)

        def width(i, j):
            return abs(i) if half else max(abs(i), abs(j), abs(i+j))

        self.label = label
        labels = {label(i, j) for i in range(-R-3, R+4) for j in range(-R-3, R+4)
                  if width(*label(i, j)) <= R+2}
        labels = sorted(labels, key=lambda t: (width(*t), t))
        assert labels[0] == (0, 0)
        self.xy = [(i+j, j) if half else (i, j) for i, j in labels]
        self.index = {v: k for k, v in enumerate(labels)}
        self.n = n = len(labels)
        self.inner = sum(3 << (2*u) for u, v in enumerate(labels) if width(*v) <= R)
        self.cols, self.rows = [], [0]*(2*n)
        for u, (i, j) in enumerate(self.xy):
            if width(*labels[u]) > R+1:
                continue
            for side in (0, 1):
                t = 1-2*side
                indices = (2*self.index[label(i+t, j)]+side,
                           2*self.index[label(i, j+t)]+side, 2*u+1-side)
                assert len(self.cols) == 2*u+side and len(set(indices)) == 3
                for r in indices:
                    self.rows[r] |= 1 << len(self.cols)
                used = sum(1 << r for r in indices)
                pending = sum(1 << (r ^ 1) for r in indices) & self.inner
                self.cols.append((used, pending, indices))
        self.ban = [self.rows[r[0]] | self.rows[r[1]] | self.rows[r[2]]
                    for _, _, r in self.cols]
        self.deletes = [~(self.rows[2*i] | self.rows[2*i+1]) for i in range(n)]

    def choices(self, V, strict, F, B):
        """整周计，禁止 (-B/224, F/224) 去掉零角。只删确定被禁止的标签。"""
        possible = (1 << len(self.cols))-1
        split = {}
        for idx, (a, b) in enumerate(self.xy):
            if not idx:
                continue
            lo = min((224*(a*x+b*y))//h for x, y, h in V)
            hi = max(-((-224*(a*x+b*y))//h) for x, y, h in V)
            for n in range((lo-F)//224, (hi+B)//224+1):
                k = 224*n
                L, H = k-B, k+F
                if H <= lo or L >= hi or lo == hi == k:
                    continue
                # 穿过禁区的一条边界或零角时，保留两侧。
                for m in (L, H, k):
                    if lo < m < hi:
                        split[idx] = (canonical((224*a, 224*b, -m)), False)
                        break
                if idx in split:
                    break
                # 如只在支撑面上有例外值，可把该面单列，其他部分保留严格不等式。
                for m, w in ((L, 1), (H, -1), (k, 1 if k == lo else -1)):
                    if m == lo or m == hi:
                        r = canonical((224*a*w, 224*b*w, -m*w))
                        if r not in strict:
                            split[idx] = (r, True)
                            break
                if idx not in split:
                    possible &= self.deletes[idx]
                break
        return possible, split

    def test(self, V, strict, F, B, banned=()):
        choices, split = self.choices(V, strict, F, B)
        for i, j, side in banned:
            u = self.index[self.label(i, j)]
            assert 2*u+side < len(self.cols)
            choices &= ~(1 << (2*u+side))
        count = 0

        def visit(used, pending, possible):
            nonlocal count
            count += 1
            if count > 600:
                # 只要求继续分割角度盒。此分支绝不用于宣告无解。
                return (1 << (2*self.n))-1
            if not pending:
                return used
            width = 4
            left = pending
            while left:
                bit = left & -left
                left -= bit
                options = self.rows[bit.bit_length()-1] & possible
                n = options.bit_count()
                if n == 0:
                    return 0
                if n < width:
                    best, width = options, n
                    if n == 1:
                        break
            while best:
                bit = best & -best
                best -= bit
                i = bit.bit_length()-1
                v, t, _ = self.cols[i]
                out = visit(used | v, (pending | t) & ~(used | v), possible & ~self.ban[i])
                if out:
                    return out
            return 0

        used = visit(0, 3, choices)
        if not used:
            return None, count
        for i, constraint in split.items():
            if used >> (2*i) & 3:
                return (i, constraint), count
        return (self.n, None), count

    def verify(self, tests, closed=()):
        if self.half:
            V = ((0, 1, 2), (3, 11, 28))
        else:
            V = ((0, 0, 1), (1, 1, 2), (0, 1, 1))
        strict = ((1, 0, 0), (-1, 1, 0), (-1, -1, 1))
        if not self.half:
            strict += ((7, -7, 5), (0, 7, -2))
        for r in strict+closed:
            V = clip(V, r)
        cells = nodes = 0

        def visit(V, strict):
            nonlocal cells, nodes
            if not valid(V, strict, self.half):
                return
            cells += 1
            best = self.n, None
            for test in tests:
                option, calls = self.test(V, strict, *test)
                nodes += calls
                if option is None:
                    return
                if option[0] < best[0]:
                    best = option
            if best[1] is None:
                raise RuntimeError(("unresolved", V, tests))
            r, active = best[1]
            visit(clip(V, neg(r)), strict)
            if active:
                visit(V, strict+(r,))
            else:
                visit(clip(V, r), strict)

        visit(V, strict)
        return cells, nodes


if __name__ == "__main__":
    tests = [[(112, 0)], [(64, 20)], [(84, 0), (64, 14)], [(98, 0), (64, 7)]]
    G = Local(6)
    H = Local(8, True)
    low, high = ((-16, 0, 1),), ((16, 0, -1),)
    for query in tests:
        print(query, G.verify(query), H.verify(query, low))
    print("half large", H.verify([(96, 0)], high))
    for col in ((-1, 0, 0), (0, 1, 0), (-1, 0, 1), (0, 1, 1)):
        print("forbidden column", col, H.verify([(64, 0, [col])], high))
