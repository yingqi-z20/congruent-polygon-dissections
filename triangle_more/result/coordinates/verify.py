"""只用 Python 标准库复核 3q 等分的坐标证书，并定位任一开三角室。"""

from __future__ import annotations

import argparse
import gzip
import json
from itertools import permutations
from pathlib import Path

if not __debug__:
    raise RuntimeError("复核时请启用 Python 断言")

ALL = tuple(permutations(range(3)))
EVEN = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
UN = (1, 0, -1)
E, F, NW, W, S, SE = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
# (起始横坐标，起始行，行数，推进次数) 全为整数。


def permute(p, x):
    return tuple(x[i] for i in p)


def add(u, v, j=1):
    return tuple(a + j * b for a, b in zip(u, v))


def row(move, k, m):
    """在第 k 个受影响行上，返回一个操作所铺的半开整数区间。"""
    tag, x, y, n, d = move
    if tag == "v":
        return x, x + d
    if tag == "g":
        return x - k, x - k + d
    if tag == "f":
        return x, x + 1 + (m if k == 0 else 0)
    if tag == "b":
        return x - (m if k == m else 0), x + 1
    if tag == "s":
        return x - k, x - k + 1 + (m if k == m else 0)
    if tag == "c":
        return x if k == 0 else x + m - k, x + m - k + 1
    raise ValueError(f"未知的操作 {tag}")


def tile(move, u, v, q):
    """已知格点 (u,v) 在该操作中，恢复中心和两条臂的单位方向。"""
    tag, x, y, _, _ = move
    m = q // 2
    if tag == "v":
        return (u, y + ((v - y) // q) * q + m), F, S
    if tag == "g":
        return (u + (v - y) - m, y + m), NW, SE
    if tag == "f":
        return (x, y), E, F
    if tag == "b":
        return (x, y + m), W, S
    if tag == "s":
        return (x - m, y + m), E, SE
    if tag == "c":
        return (x + m, y), W, NW
    raise ValueError(f"未知的操作 {tag}")


def horizontal(start, x, y, q):
    return (start + ((x - start) // q) * q + q // 2, y), E, W


class Board:
    def __init__(self, path):
        with gzip.open(path, "rt", encoding="ascii") as f:
            self.q, self.H, self.W = q, H, width = tuple(map(int, next(f).split()))
            self.moves = []
            for line in f:
                tag, *data = line.split()
                assert len(data) == 4 and tag in ("v", "g", "f", "b", "s", "c")
                self.moves.append((tag, *map(int, data)))
        assert q >= 3 and q % 2 and H >= 2 * q and H % q == 0
        assert width >= H and width % q == 0
        self.h = H - q
        self.t = self.h // q
        self.D = 2 * self.h
        self.L = 2 * self.t * width
        self.N = 3 * self.L
        self.extra = []
        self._verify_small()
        self._verify_large()

    def _verify_small(self):
        q, H, m, h = self.q, self.H, self.q // 2, self.h
        # 每行已覆盖 [0,front[i])。跨过的空白须能用水平直条补齐。
        front = [0] * H
        residue = [0] * H

        def verify(move):
            tag, x, y, count, d = move
            assert 0 <= y < y + count <= H and 1 <= d < q
            if tag == "v":
                assert count % q == 0
                assert max(front[y : y + count]) <= x
                assert residue[y : y + count].count(x % q) == count
                front[y : y + count] = [x + d] * count
                residue[y : y + count] = [(x + d) % q] * count
                return
            if tag == "g":
                assert count == q
            else:
                assert count == m + 1 and d == 1
            total = 0
            for k in range(count):
                lo, hi = row(move, k, m)
                assert front[y + k] <= lo < hi and (lo - front[y + k]) % q == 0
                front[y + k] = hi
                residue[y + k] = hi % q
                total += hi - lo
            assert total == q * d

        for r in self.moves:
            verify(r)
        for i, v in enumerate(front):
            gap = self.W - (i if i < q else 0) - v
            assert gap >= 0 and gap % q == 0
        # 把最上面一组梯形边界逐行移到底部，得到第二条可复用的带。
        for k in reversed(range(q)):
            x = max(front[k + 1 : k + 1 + h])
            r = ("v", x, k + 1, h, 1)
            self.extra.append(r)
            verify(r)
        for i, v in enumerate(front):
            gap = self.W - (i - h if i >= h else 0) - v
            assert gap >= 0 and gap % q == 0

    def strips(self, y):
        q, w, t, h = self.q, self.W, self.t, self.h
        for mirror in (False, True):
            for j in range(t):
                top = h - (j + 1) * q
                i = y - top
                if not 0 <= i < self.H:
                    continue
                if not mirror:
                    lo = j * w
                    hi = (j + 1) * w - (i - h if i >= h else 0)
                else:
                    end = (t + j + 1) * w + (j + 1) * q
                    lo = end - w - (i if i >= q else 0)
                    hi = end - i
                yield mirror, i, lo, hi

    def _verify_large(self):
        q, h, D, w, L = self.q, self.h, self.D, self.W, self.L
        assert D == 2 * h and h >= q and D % q == 0 and L % D == 0
        for y in range(D):
            front = 0
            for mirror, i, lo, hi in self.strips(y):
                needed = w - (
                    (i if i < q else 0) if mirror else (i - h if i >= h else 0)
                )
                assert hi - lo == needed and front <= lo and (lo - front) % q == 0
                front = hi
            gap = L + h - y - front
            assert gap >= 0 and gap % q == 0
        # 两种大梯形每 D 行重用同一条带。左侧矩形用竖直直条。
        for e in (1, 2):
            pad_last = L - h - (e - 1) - (L // D - 1) * D
            assert pad_last >= 0
            # 初行宽度 2L-(e-1)，每行递减 1。
            assert L - h - (e - 1) + (L + h) == 2 * L - (e - 1)
            n = self.N + 1 - e
            assert 3 * L * (2 * (2 * L - (e - 1)) - L + 1) == n * (n + 1)
        assert (2 * self.N * self.N) % q == 0

    def _small(self, x, y, is_A):
        """小带 A 或 B 上的单格查询。"""
        q = self.q
        front = 0
        for seq in (self.moves, () if is_A else self.extra):
            for r in seq:
                k = y - r[2]
                if not 0 <= k < r[3]:
                    continue
                lo, hi = row(r, k, q // 2)
                if x < lo:
                    return horizontal(front, x, y, q)
                if x < hi:
                    return tile(r, x, y, q)
                front = hi
        return horizontal(front, x, y, q)

    def _band(self, x, y):
        q = self.q
        front = 0
        for mirror, i, lo, hi in self.strips(y):
            if x < lo:
                return horizontal(front, x, y, q)
            if x < hi:
                if not mirror:
                    center, u, v = self._small(x - lo, i, False)
                    return add(center, (lo, y - i)), u, v
                center, u, v = self._small(hi - 1 - x, i, True)

                # (x',y') -> (hi+i-1-x'-y',y-i+y')，含关于斜轴的镜像。
                def lin(p):
                    return -p[0] - p[1], p[1]

                return add(lin(center), (hi + i - 1, y - i)), lin(u), lin(v)
            front = hi
        return horizontal(front, x, y, q)

    def lookup(self, e, b):
        """两个大棋盘在三维非负整数坐标中的查询。"""
        L, h, D, q = self.L, self.h, self.D, self.q
        assert e in (1, 2) and sum(b) == self.N - e and min(b) >= 0
        which = [j for j in range(3) if b[j] >= L > b[(j + 1) % 3]]
        assert len(which) == 1
        j = which[0]
        x, y = b[j] - L, b[(j + 1) % 3]
        top = y // D * D
        pad = L - h - (e - 1) - top
        if x < pad:
            center, u, v = (x, (y // q) * q + q // 2), F, S
        else:
            mid, u, v = self._band(x - pad, y - top)
            center = add(mid, (pad, top))

        def three(p, total):
            t = p[0], p[1], total - p[0] - p[1]
            return t[-j:] + t[:-j]

        return three(add(center, (L, 0)), self.N - e), three(u, 0), three(v, 0)

    def cell(self, e, b, tau):
        q, N = self.q, self.N
        assert tau in ALL
        c, u, v = self.lookup(e, b)
        arms = []
        for direction in (u, v):
            (sigma,) = [p for p in ALL if permute(p, direction) == UN]
            arms.append((sigma, direction))
            assert min(add(c, direction, q // 2)) >= 0
        assert (arms[0][0] in EVEN) != (arms[1][0] in EVEN)
        choices = [
            (s, j)
            for s, d in arms
            for j in range(q // 2 + 1)
            if b == add(c, d, j) and (j or ((s in EVEN) == (tau in EVEN)))
        ]
        ((sigma, j),) = choices
        # Q sigma = tau。副本序号为 1..3q。
        Q = tuple(sigma.index(i) for i in tau)
        num = 1 + EVEN.index(Q) if j == 0 else 4 + 6 * (j - 1) + ALL.index(Q)
        assert 1 <= num <= 3 * q
        corners = (
            ((0, 0, 6), (0, 3, 3), (2, 2, 2))
            if e == 1
            else ((0, 6, 6), (3, 3, 6), (4, 4, 4))
        )

        def vertices(center, p):
            return [permute(p, add(f, center, 6)) for f in corners]

        source, target = vertices(c, sigma), vertices(b, tau)
        assert [permute(Q, add(t, UN, 6 * j)) for t in source] == target
        assert all(sum(t) == 6 * N and min(t) >= 0 for t in source + target)
        return dict(
            copy=num,
            j=j,
            Q=Q,
            center=c,
            arms=[u, v],
            sigma=sigma,
            source6=source,
            target6=target,
        )

    def point(self, nums):
        """输入三个整数的比例。落在分室边界上时要求改查具体小室。"""
        den = sum(nums)
        if min(nums) < 0 or den <= 0:
            raise ValueError("需要三个非负的重心坐标分子，至少一个为正")
        parts = [divmod(x * self.N, den) for x in nums]
        rem = [z[1] for z in parts]
        if 0 in rem or len(set(rem)) < 3:
            raise ValueError("该点位于小室边界，请用 --cell 查询指定闭室")
        order = sorted(range(3), key=rem.__getitem__)
        tau = tuple(order.index(i) for i in range(3))
        b = tuple(parts[i][0] for i in order)
        return self.cell(self.N - sum(b), b, tau)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--cell", type=int, nargs=4, metavar=("E", "I", "J", "PERM"))
    group.add_argument("--point", type=int, nargs=3, metavar=("X", "Y", "Z"))
    args = parser.parse_args()
    board = Board(args.file)
    if args.cell:
        e, i, j, order = args.cell
        assert 0 <= order < 6
        result = board.cell(e, (i, j, board.N - e - i - j), ALL[order])
    elif args.point:
        result = board.point(args.point)
    else:
        result = dict(
            copies=3 * board.q,
            q=board.q,
            N=board.N,
            H=board.H,
            W=board.W,
            runs=len(board.moves),
            triangles_per_copy=2 * board.N**2 // board.q,
            verified=True,
        )
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    main()
