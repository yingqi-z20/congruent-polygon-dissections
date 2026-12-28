"""定理 28。用精确整数裁剪正半轴中心的角度区域。Python 3.10+。"""

from verify_negative import Local, canonical, clip, dot, neg, valid


# 每条直线用 A*x+B*y+C=0 的系数表示。
HALF = (2, 2, -1)
DOUBLE_X = (4, -2, 1)
DOUBLE_Y = (2, -4, 3)
FIFTH = {k: (1, -5, k) for k in (2, 3, 4)}
SIXTH = (0, 6, -5)
OTHERS = (DOUBLE_X, DOUBLE_Y, *FIFTH.values(), SIXTH)
ANCHORS = ((0, 0, 1), (-1, 0, 0), (0, -1, 0))


def markers(line):
    """定理 29 用到的强制正列。"""
    if line == FIFTH[4]:
        return [(0, j) for j in (-19, -14, -9, -7, -1, 1, 7, 12, 17, 22)]
    if line == SIXTH:
        return [(i, 1) for i in (-5, -4, -3, -2, 0)] + [
            (i, 3) for i in (-2, 2, 3, 4, 5)] + [(0, 5)]
    return []


class Query(Local):
    def __init__(self, R, line=None):
        self.line = line
        if line is None or line == HALF:
            super().__init__(R, line == HALF)
            return
        self.half = False
        if line == DOUBLE_X:
            D, N = 2, 2

            def label(i, j):
                return i+2*j, j % 2

            def pair(i, j):
                return i-2*j, j
        elif line == DOUBLE_Y:
            D, N = 2, 2

            def label(i, j):
                return 2*i+j, i % 2

            def pair(i, j):
                return j, i-2*j
        elif line in FIFTH.values():
            D, N = 5, 1

            def label(i, j):
                return 5*i+j, 0

            def pair(i, j):
                return 0, i
        else:
            assert line == SIXTH
            D, N = 1, 6

            def label(i, j):
                return i, j % 6

            def pair(i, j):
                return i, j

        def width(v):
            return (abs(v[0])+D-1)//D

        self.label = label
        bound = (R+2)*D
        labels = sorted(((i, j) for i in range(-bound, bound+1) for j in range(N)),
                        key=lambda t: (width(t), t))
        self.xy = [pair(*w) for w in labels]
        assert labels[0] == (0, 0) and [label(*p) for p in self.xy] == labels
        self.index = {v: k for k, v in enumerate(labels)}
        self.n = n = len(labels)
        self.inner = sum(3 << (2*u) for u, v in enumerate(labels) if width(v) <= R)
        self.cols, self.rows = [], [0]*(2*n)
        for u, (i, j) in enumerate(self.xy):
            if width(labels[u]) > R+1:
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

    def arc(self, V, anchor, low):
        """限制零角正行的覆盖列，并对各列加入支撑法向弧条件。"""
        ai, aj, side = anchor
        selected = 2*self.index[self.label(ai, aj)]+side
        assert self.rows[0] >> selected & 1 and (side == 0 or ai == aj == 0)
        possible = ~self.rows[0] | 1 << selected
        separate = {}
        for idx, (a, b) in enumerate(self.xy[:len(self.cols)//2]):
            for ss in (0, 1):
                c = 2*idx+ss
                aa, bb = a*(1-2*ss), b*(1-2*ss)
                direct = (aa, bb) in ((0, 0), (-1, 0), (0, -1))
                aa -= ai
                bb -= aj
                if aa == bb == 0:
                    continue
                lo = min(224*(aa*x+bb*y)//d for x, y, d in V)
                hi = max(-((-224*(aa*x+bb*y))//d) for x, y, d in V)
                # 第一个右端点严格大于 lo 的允许开区间。
                left = low + (64 if direct else 48)
                right = low + 16 + (160 if direct else 176)
                offset = 224*((lo-right)//224+1)
                left += offset
                right += offset
                assert right-224 <= lo < right
                if hi <= left:
                    possible &= ~(1 << c)
                elif lo < left or hi > right:
                    m = left if lo < left else right
                    assert lo < m < hi
                    separate[c] = (canonical((224*aa, 224*bb, -m)), False)
        return possible, separate

    def run(self, V, strict, F, B, arc=None, banned=()):
        possible, split = self.choices(V, strict, F, B)
        colsplit = {}
        if arc:
            ok, colsplit = self.arc(V, *arc)
            possible &= ok
        for i, j, side in banned:
            idx = 2*self.index[self.label(i, j)]+side
            assert idx < len(self.cols)
            possible &= ~(1 << idx)
        count = 0

        def visit(used, pending, possible, chosen):
            nonlocal count
            count += 1
            if count > 600:
                return -1, -1
            if not pending:
                return used, chosen
            width = 4
            left = pending
            while left:
                bit = left & -left
                left -= bit
                options = self.rows[bit.bit_length()-1] & possible
                n = options.bit_count()
                if not n:
                    return None
                if n < width:
                    best, width = options, n
                    if n == 1:
                        break
            while best:
                bit = best & -best
                best -= bit
                i = bit.bit_length()-1
                v, t, _ = self.cols[i]
                out = visit(used | v, (pending | t) & ~(used | v),
                            possible & ~self.ban[i], chosen | bit)
                if out:
                    return out
            return None

        out = visit(0, 3, possible, 0)
        if out is None:
            return None, count
        used, chosen = out
        best = self.n, None
        for i, constraint in split.items():
            if used >> (2*i) & 3:
                best = i, constraint
                break
        for i, constraint in colsplit.items():
            if i//2 >= best[0]:
                break
            if chosen >> i & 1:
                best = i//2, constraint
                break
        return best, count

    def prove(self, tests, closed=()):
        V = ((0, 0, 1), (1, 1, 2), (0, 1, 1))
        strict = ((1, 0, 0), (-1, 1, 0), (-1, -1, 1))
        if self.line:
            V = clip(clip(V, self.line), neg(self.line))
        for r in closed:
            V = clip(V, r)
        cells = nodes = 0

        def visit(V, strict):
            nonlocal cells, nodes
            if not valid(V, strict, self.half):
                return
            if self.line is None and any(all(dot(p, r) == 0 for p in V) for r in OTHERS):
                return
            cells += 1
            best = self.n, None
            for test in tests:
                option, calls = self.run(V, strict, *test)
                nodes += calls
                if option is None:
                    return
                if option[0] < best[0]:
                    best = option
            if best[1] is None:
                raise RuntimeError(("unresolved", V, tests, self.line))
            r, active = best[1]
            visit(clip(V, neg(r)), strict)
            if active:
                visit(V, strict+(r,))
            else:
                visit(clip(V, r), strict)

        visit(V, strict)
        return cells, nodes


def complement(line, root, j):
    """不属于正文保留区域的各闭半空间。空元组表示整片区域均须排除。"""
    if line is None:
        if root == 0 and 5 <= j <= 8:
            return ((-14, 0, 5), (0, -7, 4))
        if root == 2 and j in (7, 8):
            return ((84, 0, -15), (-84, 0, 13), (0, 84, -57), (0, -84, 55))
    if line == HALF and root == 1 and j == 9:
        return ((-7, 0, 1), (6, 0, -1))
    if line == DOUBLE_X and root == 1 and j <= 6:
        return ((-7, 0, 1), (7, 0, -2))
    if line == DOUBLE_Y and root == 2 and j >= 7:
        return ((0, 7, -6), (0, -7, 5))
    if line == FIFTH[2] and root == 2 and j == 5:
        return ((100, 0, -1),)
    if line == FIFTH[3] and root == 2 and j == 8:
        return ((100, 0, -1),)
    return ()


def combine(pairs):
    return tuple(map(sum, zip(*pairs)))


def check(line):
    if line in (SIXTH, FIFTH[4]):
        G = Query(5, line)
        cut = 42 if line == SIXTH else 21
        gap = G.prove([(112, 0)])
        domain = G.prove([(32, 32)], ((cut, 0, -1),))
        forced = [G.prove([(32, 32, None, [(i, j, 0)])]) for i, j in markers(line)]
        print(line, gap, domain, len(forced), combine(forced), flush=True)
        return
    gap = Query(6, line).prove([(64, 0), (32, 32)])
    G = Query(5 if line is None else 7, line)
    cases = []
    for root, col in enumerate(ANCHORS):
        for j in range(4, 10):
            tests = [(32, 32, (col, 16*j))]
            outside = complement(line, root, j)
            if outside:
                cases.extend(G.prove(tests, (s,)) for s in outside)
            else:
                cases.append(G.prove(tests))
    print(line, gap, len(cases), combine(cases), flush=True)
    if line == HALF:
        print("half forced", G.prove([(32, 32, (ANCHORS[1], 144), [(2, 0, 0)])]))


if __name__ == "__main__":
    for line in (None, HALF, *OTHERS):
        check(line)

