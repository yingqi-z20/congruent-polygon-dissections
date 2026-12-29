"""Quarter-circle gap test. All computations use Python integers.

The two equations at a site have row numbers 2*j and 2*j+1. A column
has three entries. Exterior rows of the finite lattice are unconstrained.
All search cutoffs keep the corresponding possibility.
"""
from collections import Counter
from fractions import Fraction
from math import gcd
from itertools import product


def require(test, *where):
    if not test:
        raise ValueError(where)


def bits(mask):
    while mask:
        z = mask & -mask
        yield z.bit_length()-1
        mask -= z


class Window:
    def __init__(self, radius, budget):
        self.budget = budget
        self.queries = self.nodes = self.over = 0
        coords = []
        for n in range(radius+3):
            for i, j in product(range(-n, n+1), repeat=2):
                if max(abs(i), abs(j), abs(i+j)) == n:
                    coords.append((i, j))
            if n == radius:
                m = 2*len(coords)
            if n == radius+1:
                count = 2*len(coords)
        self.xy = coords
        self.cols = []
        self.rows = [0]*m
        self.pattern = []
        for u in range(count):
            i, j = coords[u//2]
            sign = 1-2*(u % 2)
            sites = (coords.index((i+sign, j)), coords.index((i, j+sign)))
            col = (u ^ 1, 2*sites[0]+u % 2, 2*sites[1]+u % 2)
            self.cols.append(col)
            for r in col:
                if r < m:
                    self.rows[r] |= 1 << u
            self.pattern.append(sum(1 << r for r in col if r < m))
        self.block = []
        for col in self.cols:
            mask = 0
            for r in col:
                if r < m:
                    mask |= self.rows[r]
            self.block.append(mask)
        self.even = sum(1 << r for r in range(0, m, 2))
        require(all(x.bit_count() == 3 for x in self.rows))
        self.all = (1 << count)-1

    def test(self, allowed, root):
        """root -1 requests L_0. Otherwise select the indicated column."""
        self.queries += 1
        left = self.budget

        def visit(taken, pool):
            nonlocal left
            self.nodes += 1
            if not left:
                self.over += 1
                return True
            left -= 1
            # At every site with one covered row the other row is mandatory.
            single = (taken ^ (taken >> 1)) & self.even
            need = ((single | (single << 1)) | 3) & ~taken
            if not need:
                return True
            best = 4
            for i in bits(need):
                avail = pool & self.rows[i]
                if not avail:
                    return False
                n = avail.bit_count()
                if n < best:
                    pick, best = avail, n
            for u in bits(pick):
                if visit(taken | self.pattern[u], pool & ~self.block[u]):
                    return True
            return False

        if root == -1:
            return visit(0, allowed)
        return bool((allowed >> root) & 1) and visit(
            self.pattern[root], allowed & ~self.block[root])

    def stats(self):
        return self.queries, self.nodes, self.over


def corners():
    """Write Q=h/4 and take the occupied arc within [0,3Q].
    First cone b=Q+B: L_0 is required, upper endpoint excluded.
    Other cone b=3Q-a-B: the whole occupied arc can be taken open.
    """
    win = Window(3, 5000)

    def possible(free, root):
        allowed = 0
        for u, col in enumerate(win.cols):
            if all(free(*win.xy[r//2]) for r in col):
                allowed |= 1 << u
        return win.test(allowed, root)

    # a,B > 0. The signs of i*a-j*B are constant between consecutive ratios.
    crit = sorted({Fraction(j, i) for i, j in win.xy if i*j > 0})
    samples = (crit + [crit[0]/2, 2*crit[-1]] +
               [(x+y)/2 for x, y in zip(crit, crit[1:])])
    for r in samples:
        def free(i, j):
            residue = -j % 4
            v = i*r.numerator-j*r.denominator
            return not (residue == 0 and v < 0 or residue == 3 and v >= 0)
        require(not possible(free, -1), 'first', r)

    # Exclude P at Q-u for 0<=u<=a+B, then at 2Q-u for 0<=u<=a.
    # The residual offset of a site (i,j) is (i+j)*a+j*B-u.
    for c in (1, 2):
        def free(i, j):
            r = (c+j) % 4
            return not (r == 0 and i+j <= 0 and j <= 0 or
                        r == 3 and i+j >= 1 and j >= int(c == 1))
        require(not possible(free, 0), 'second', c)
    require(not win.over)
    print('axial tests', len(samples), 2, 'queries nodes cutoffs', *win.stats())


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


class Periods:
    def __init__(self):
        self.first = None
        self.normal = None
        self.rank = 0

    def add(self, v):
        if v == (0, 0, 0):
            return
        if not self.rank:
            self.first = v
            self.rank = 1
        elif self.rank == 1:
            w = cross(self.first, v)
            if any(w):
                self.normal = w
                self.rank = 2
        elif self.rank == 2 and dot(v, self.normal):
            self.rank = 3

    def proves(self, a, b, n):
        """Could the computed space contain the actual plane
        {(i,j,k) : alpha*i - beta*j + k = 0}?
        """
        if self.rank <= 1:
            return True
        if self.rank == 3:
            return False
        x, y, z = self.normal
        if not z:
            return True
        d = gcd(x, y, z) * (1 if z > 0 else -1)
        A, B, H = x//d, -y//d, z//d
        # A,B,H would equal the original reduced integer parameters.
        return not (0 < A < B and A+B < H and H % 6 == 0 and
                    gcd(A, 6) == 1 and (A-B) % 6 == 0 and
                    3*(A+B) % H != 0 and
                    a*H <= A*n <= (a+1)*H and b*H <= B*n <= (b+1)*H)


class Cells:
    """For n cells on each parameter axis, use m cells on the angle circle."""
    def __init__(self, n, factor, win):
        self.win, self.n, self.factor = win, n, factor
        self.m = n*factor
        require(self.m % 4 == 0)
        self.count = Counter()

    def setup(self, a, b):
        self.a, self.b = a, b

        def shift(i, j):
            x = i*a-j*b
            return (self.factor*(x+min(0, i)-max(0, j)),
                    self.factor*(x+max(0, i)-min(0, j)))
        self.move = [shift(i, j) for i, j in self.win.xy]
        self.edges = [(i, j, *shift(i, j))
                      for i, j in ((1, 0), (-1, 0), (0, 1), (0, -1))]
        self.allowed = [[int(4*k < 3*self.m) for k in range(self.m)] for d in range(3)]

    def prefix(self):
        self.sums = []
        for p in self.allowed:
            t = [0]
            for b in p+p:
                t.append(t[-1]+b)
            self.sums.append(t)

    def has(self, k, d, s):
        lo, hi = self.move[s]
        i = (k+lo) % self.m
        seq = self.sums[d]
        return seq[i+min(hi-lo+1, self.m)] != seq[i]

    def reduce(self, trial):
        self.prefix()
        change = 0
        for d in range(2):
            for k, live in enumerate(self.allowed[d]):
                if not live:
                    continue
                ok = all(self.has(k, 2, r//2) for r in self.win.cols[d])
                if ok and trial:
                    mask = 0
                    for col, rows in enumerate(self.win.cols):
                        if self.has(k, col % 2, col//2) and all(
                                self.has(k, 2, r//2) for r in rows):
                            mask |= 1 << col
                    ok = self.win.test(mask, d)
                if not ok:
                    self.allowed[d][k] = 0
                    change += 1
        self.prefix()
        for k, live in enumerate(self.allowed[2]):
            if live and any(not any(self.has(k, u % 2, u//2) for u in bits(m))
                            for m in self.win.rows[:2]):
                for row in self.allowed:
                    row[k] = 0
                change += 1
        return bool(change)

    def graph(self):
        m, p = self.m, self.allowed
        coord = [None]*m
        space = Periods()
        for start in range(m):
            if not p[2][start] or coord[start] is not None:
                continue
            queue = [start]
            coord[start] = (0, 0, 0)
            for k in queue:
                x, y, z = coord[k]
                for i, j, lo, hi in self.edges:
                    f = int(i+j < 0)
                    for r in range(k+lo, k+hi+1):
                        turn, u = divmod(r, m)
                        if not p[2][u] or not (p[f][k] or p[1-f][u]):
                            continue
                        v = (x+i, y+j, z-turn)
                        if coord[u] is None:
                            coord[u] = v
                            queue.append(u)
                        else:
                            space.add(tuple(a-b for a, b in zip(v, coord[u])))
                            if space.rank == 3:
                                return space
        return space

    def closes(self, space, a, b):
        return space.proves(a, b, self.n)

    def check(self, a, b):
        n = self.n
        if a > b or a+b >= n:
            return True
        # Componentwise bounds on the three sorted gap lengths.
        x, y, z = sorted((a, b, n-a-b-2))
        X, Y, Z = sorted((a+1, b+1, n-a-b))
        if 4*min(Y, n-2*y, Z-x) <= n:
            self.count['barrier'] += 1
            return True
        if 16*a >= 3*n and 16*(b+1) <= 5*n:
            self.count['middle'] += 1
            return True
        if 64*(a+1) <= n and (15*n <= 64*b and 64*(b+1) <= 17*n or
                              47*n <= 64*b and 64*(b+1) <= 49*n):
            self.count['axial'] += 1
            return True
        self.setup(a, b)
        for t in range(6):
            change = self.reduce(t > 0)
            space = self.graph()
            if self.closes(space, a, b):
                self.count['rank'+str(space.rank)] += 1
                return True
            if not change and t:
                break
        self.count['split'] += 1
        return False


def run(base=64, factor=2, radius=2, budget=16):
    require(base % 64 == 0)
    n = base
    pairs = [(a, b) for a in range(n//2) for b in range(a, n-a)]
    for level in range(6):
        grid = Cells(n, factor, Window(radius, budget))
        nxt = []
        for a, b in pairs:
            if not grid.check(a, b):
                nxt.extend((2*a+i, 2*b+j) for i, j in product(range(2), repeat=2))
        print('n', n, 'input', len(pairs), 'outcomes', sorted(grid.count.items()),
              'queries nodes cutoffs', *grid.win.stats(), flush=True)
        if not nxt:
            return
        pairs = nxt
        n *= 2
    raise ValueError('unresolved cells', pairs[:5])


if __name__ == '__main__':
    corners()
    run()
