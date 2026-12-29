"""Exact finite part of 单角大平移.md. Run with Python 3, no packages.

Coordinates are in turns. For each sign of the limiting B, test Y at
an arbitrarily small fixed positive angle, and X at its two extremes.
We include all faces and edges, and all one-sided signs of angles with
zero limiting displacement, with the signs shared by the two extremes.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import pairwise, product

one = F(1)
H = F(1, 2)


def samples(lines, l, r):
    # Boundaries, points of the arrangement, and one per open interval.
    pts = sorted(set(lines) | {l, r})
    pts = [x for x in pts if l <= x <= r]
    return sorted(set(pts + [(u + v) / 2 for u, v in pairwise(pts)]))


def arrangement(lines, l, r, u, v):
    # Lines y = a*x + b. Sort order is constant between consecutive
    # abscissae of intersections. Include both horizontal boundaries.
    lines = sorted(set(lines) | {(0, u), (0, v)})
    crossing = {F(d - b, a - c) for (a, b), (c, d) in product(lines, repeat=2) if a > c}
    for x in samples(crossing, l, r):
        for y in samples([a * x + b for a, b in lines], u, v):
            yield x, y


def points(r):
    return [(i, j) for i, j in product(range(-r, r + 1), repeat=2) if abs(i + j) <= r]


class Board:
    """Label i*A-j*B. Each column covers three rows, with row type 0
    or 1 for the two representations of L. Both types must be covered
    together inside radius r. Outside, we only keep disjointness.
    Ignoring identities of labels in the true group can only relax this.
    """

    def __init__(self, r):
        center = points(r)
        self.keys = [(i, j, k) for i, j in points(r + 1) for k in [0, 1]]
        self.inc = [
            ((i, j, 1 - k), (i + 1 - 2 * k, j, k), (i, j + 1 - 2 * k, k))
            for (i, j, k) in self.keys
        ]
        axes = center + [t for t in points(r + 2) if t not in center]
        self.first = self.keys.index((0, 0, 0))
        self.root = 2 * axes.index((0, 0))
        self.mask = (4 ** len(center) - 1) // 3
        self.cols = [
            sum(1 << (2 * axes.index((i, j)) + k) for i, j, k in c) for c in self.inc
        ]
        self.rows = [
            [n for n, c in enumerate(self.cols) if c >> i & 1]
            for i in range(2 * len(center))
        ]
        assert all(len(a) == 3 for a in self.rows)
        self.budget = 50000
        self.limits = 0
        self.sat = lru_cache(None)(self._sat)

    def _sat(self, allowed, xp):
        cols, rows, mask = self.cols, self.rows, self.mask
        nodes = self.budget

        def fill(t):
            nonlocal nodes
            nodes -= 1
            if nodes <= 0:
                self.limits += 1
                return True  # no exclusion on exhaustion
            # A bit of q marks a site covered on exactly one side.
            q = mask & (t ^ (t >> 1))
            if not q:
                return True
            best = 4
            while q:
                x = (q & -q).bit_length() - 1
                q ^= 1 << x
                opts = [
                    n
                    for n in rows[x + ((t >> x) & 1)]
                    if allowed >> n & 1 and not (t & cols[n])
                ]
                if not opts:
                    return False
                if len(opts) < best:
                    choices = opts
                    best = len(opts)
                    if best == 1:
                        break
            return any(fill(t | cols[n]) for n in choices)

        root = [self.first] if xp else rows[self.root]
        return any(allowed >> n & 1 and fill(cols[n]) for n in root)


def scanY(left, right, sg, R=3):
    l, r = left, right
    board = Board(R)
    # B=sg*b, T=y, 0<f tiny
    lines = [
        (j * sg, t + H / 2 + k * H)
        for j in range(-R - 1, R + 2)
        for t in range(-R, R + 2)
        for k in [0, 1]
    ]
    lines = [
        (a, b)
        for a, b in lines
        if min(a * l + b, a * r + b) <= 1 and max(a * l + b, a * r + b) >= 0
    ]
    out = []
    pre = {
        j: sum(
            1 << n
            for n, (i, j0, k) in enumerate(board.keys)
            if j0 * (2 * k - 1) == j and all(y or x >= 0 for x, y, _ in board.inc[n])
        )
        for j in range(-R - 1, R + 2)
    }
    # m needs (T-jB) in [.25,.75) / p needs (T+jB) in (.25,.75]
    po = sum(1 << n for n, (i, j0, k) in enumerate(board.keys) if not k)
    count = 0
    for b, t in arrangement(lines, l, r, 0, one):
        count += 1
        a = 0
        for j, group in pre.items():
            x = (t - j * sg * b) % 1
            if H / 2 < x < 3 * H / 2:
                a |= group
            elif x == H / 2:
                a |= group & ~po
            elif x == 3 * H / 2:
                a |= group & po
        if board.sat(a, False):
            out.append((b, t))
    print(
        "Y",
        l,
        r,
        sg,
        R,
        "cells",
        count,
        "budget-hits",
        board.limits,
        "left",
        [(str(x), str(t)) for x, t in out],
        flush=True,
    )
    return out


def scanX(l, r, sg, R=2, y=1):
    # Here t=2*Omega mod 1. Test both possible orders of D+/D-.
    # For y=1, both <= b and the smaller <= b/2. For y=0 both vanish.
    if not 2 <= R <= 5 or not 0 <= l <= r <= H:
        raise ValueError()
    board = Board(R)
    jmax = R + 1
    lines = [
        (j * sg + dx, t + dc)
        for j in range(-jmax, jmax + 1)
        for t in range(-R, R + 2)
        for dx, dc in {(0, 0), (y, H), (-y, H), (H * y, H), (-H * y, H)}
    ]
    lines = [
        (a, b)
        for a, b in lines
        if min(a * l + b, a * r + b) <= 1 and max(a * l + b, a * r + b) >= 0
    ]
    # include crossing at j*b integer or half+-width
    out = []
    pre = {
        (j, k): sum(
            1 << n for n, (i0, j0, k0) in enumerate(board.keys) if j0 == j and k0 == k
        )
        for j, k in product(range(-jmax, jmax + 1), [0, 1])
    }
    count = 0
    for b, t in arrangement(lines, l, r, 0, one):
        if b <= 0:
            continue
        count += 1
        cd = [0, 0, 0, 0]
        reson = []
        for (j, k), group in pre.items():
            v = (k * t - j * sg * b) % 1
            if not v:
                reson.extend(
                    (n, *board.keys[n])
                    for n in range(len(board.keys))
                    if group >> n & 1
                )
                continue
            for q, d in enumerate([1, H, -1, -H]):
                if d > 0 and v <= H + d * b * y or d < 0 and v >= H + d * b * y:
                    cd[q] |= group

        def fast(a, p=0, m=0, cd=cd):
            return (
                board.sat(cd[0] | a | p, True)
                and board.sat(cd[3] | a | m, True)
                or board.sat(cd[1] | a | p, True)
                and board.sat(cd[2] | a | m, True)
            )

        glob = sum(1 << n for n, i, j, k in reson if j or k)
        pin = sum(1 << n for n, i, j, k in reson if not (j or k) and i >= 0)
        min0 = sum(1 << n for n, i, j, k in reson if not (j or k) and i <= 0)
        if not fast(glob, pin, min0):
            continue
        # At a resonance the true sign is the sign of i-j*w+k*h:
        # w=(B-beta)/A, h=(2*Omega-2*Omega_limit)/A. Split w
        # where a P sign changes or two M thresholds cross.
        crit = sorted({F(i, j) for n, i, j, k in reson if j and not k})
        pairs = [(i, j) for n, i, j, k in reson if k]
        crit += list(
            {F(i - a, j - h) for (i, j), (a, h) in product(pairs, repeat=2) if h < j}
        )
        found = False
        for w in samples(crit, F(-100), F(100)):
            if any(not k and i == j * w and (i - j) % 6 for n, i, j, k in reson):
                # i*A-j*B can vanish only if 6 divides i-j.
                continue
            for h in samples([j * w - i for i, j in pairs], F(-10000), F(10000)):
                p = m = 0
                for n, i, j, k in reson:
                    d = i - j * w + k * h
                    if d > 0 or (d == 0 and not k):
                        p |= 1 << n
                    if d < 0 or (d == 0 and not k):
                        m |= 1 << n
                if fast(0, p, m):
                    out.append((b, t, w, h))
                    found = True
                    break
            if found:
                break
    print(
        "X",
        l,
        r,
        sg,
        R,
        y,
        "cells",
        count,
        "budget-hits",
        board.limits,
        "left",
        [(str(x), str(t)) for x, t, w, h in out],
        flush=True,
    )
    return out


if __name__ == "__main__":
    for sg in (1, -1):
        yy = scanY(F(1, 8), F(3, 8), sg)
        xx = scanX(F(0), F(1, 8), sg)
        edge = scanX(F(1, 8), F(5, 14), sg, 4, 0)
        if any(b != F(1, 8) for b, t in yy) or xx:
            raise ArithmeticError("a cell in the first two tests survived")
        if any(b != F(5, 14) and (b, t) != (F(1, 4), H) for b, t, w, h in edge):
            raise ArithmeticError("a new boundary case survived")
