"""A vertical component with gap > 1/4 requires ord(b-a) in {2,3}.
Use the period test in gap.py followed by a leftmost occupied site test.
No floating point operations.
"""
from fractions import Fraction as F
from itertools import pairwise, product
from math import floor, lcm

if __package__:
    from .gap import Cells, Window, require
else:
    from gap import Cells, Window, require


def vertical(space):
    """Return True if undetermined, False if impossible, else the only
    possible rational r=beta-alpha with (1,1,r) in the period space.
    """
    if space.rank == 3:
        return True
    if space.rank == 0:
        return False
    if space.rank == 1:
        i, j, k = space.first
        return F(k, i) if i == j and i else False
    i, j, k = space.normal
    return F(-i-j, k) if k else i+j == 0


def samples(lo, hi, d, maximum):
    # Between successive cuts no two thresholds in theta change order.
    if lo == hi:
        yield lo
        return
    cuts = {lo, hi}
    for step in range(1, maximum+1):
        q = 4*d*step
        for p in range(floor(q*lo)+1, floor(q*hi)+1):
            cuts.add(F(p, q))
    for start, stop in pairwise(sorted(cuts)):
        yield (start+stop)/2


def impossible(win, r, lo, hi):
    maximum = max(i-j for i, j in win.xy)
    for a in samples(lo, hi, r.denominator, maximum):
        n = lcm(a.denominator, r.denominator, 4)
        A, D, E = int(n*a), int(n*r), n*3//4
        offsets = [((i-j)*A-j*D) % n if i >= j else -1 for i, j in win.xy]
        cuts = {0}
        for s in offsets:
            if s >= 0:
                cuts.update(((-s) % n, (E-s) % n))
        for t in sorted(cuts):
            if t >= E:
                break
            allowed = [s >= 0 and (t+s) % n < E for s in offsets]
            mask = 0
            for u, col in enumerate(win.cols):
                if all(allowed[j//2] for j in col):
                    mask |= 1 << u
            if win.test(mask, -1):
                return False
    return True


class Vertical(Cells):
    def __init__(self, n, factor, win, left):
        super().__init__(n, factor, win)
        self.left = left
        self.tried = {}

    def closes(self, space, a, b):
        # The previous quarter-gap theorem already guarantees rank <= 1
        # for each actual component. Only the vertical direction is at issue.
        r = vertical(space)
        if r is True:
            return False
        if r is False or r <= 0 or r >= 1 or r.denominator <= 3:
            return True
        n = self.n
        lo = max(F(a, n), F(b, n)-r)
        hi = min(F(a+1, n), F(b+1, n)-r)
        if lo > hi:
            return True
        key = (r, lo, hi)
        if key not in self.tried:
            self.tried[key] = impossible(self.left, r, lo, hi)
        return self.tried[key]


def run(base=64, factor=2, radius=2, budget=16, left_radius=3):
    require(base % 64 == 0)
    n = base
    pairs = [(a, b) for a in range(n//2) for b in range(a, n-a)]
    for level in range(6):
        left = Window(left_radius, 2000)
        grid = Vertical(n, factor, Window(radius, budget), left)
        nxt = []
        for a, b in pairs:
            if not grid.check(a, b):
                nxt.extend((2*a+i, 2*b+j) for i, j in product(range(2), repeat=2))
        print('n', n, 'input', len(pairs), 'outcomes', sorted(grid.count.items()),
              'queries nodes cutoffs', *grid.win.stats(), flush=True)
        print('leftmost ranges', len(grid.tried), 'passed', sum(grid.tried.values()),
              'ratios', *sorted({r for r, _, _ in grid.tried}),
              'queries nodes cutoffs', *left.stats(), flush=True)
        if not nxt:
            return
        pairs = nxt
        n *= 2
    raise ValueError('unresolved cells', pairs[:5])


if __name__ == '__main__':
    run()
