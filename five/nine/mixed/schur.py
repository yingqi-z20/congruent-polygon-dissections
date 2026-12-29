"""Exact certificate for the N=4 branches. Run with python-flint and no -O."""
from functools import cache
from itertools import combinations_with_replacement as words
from math import factorial, isqrt
from flint import fmpq_poly, fmpq_mpoly_ctx, nmod_mat


def vec(A, v):
    return [a*v[0]+b*v[1] for a, b in A]


class Blocks:
    def __init__(self, m, positive, negative, expected=4):
        assert m in (6, 18)
        self.m = m
        self.n = len(positive)
        self.angles = positive+negative
        assert positive[0] == negative[0] == 0
        assert self.n in (3, 4) and len(self.angles) == 5
        ctx = fmpq_mpoly_ctx.get(tuple("zxyabcd"))
        self.z, *self.v = ctx.gens()
        self.zero = self.z*0
        self.one = self.zero+1
        self.phi = self.z**(m//3) - self.z**(m//6) + 1
        self.ph = self.scalar(self.phi)
        self.units = [self.z**i % self.phi for i in range(m)]
        self.moves = [(self.zero, self.zero)]*2 + [
            (self.v[j], self.v[j+1]) for j in range(0, 6, 2)]
        self.left, self.right, self.solve = [], [], []
        for j in range(m):
            (A, B), (C, D) = self.term(j, 0, 0)
            det = (A*D-B*C) % self.phi
            if det:
                d = self.inverse(det)
                self.solve.append(((d*D, -d*B), (-d*C, d*A)))
                self.left.append([])
                self.right.append([])
            elif A:
                self.solve.append(((self.inverse(A), 0), (0, 0)))
                self.left.append([(-C, A)])
                self.right.append([(-B, A)])
            else:
                assert not (B or C or D)
                self.solve.append(((0, 0), (0, 0)))
                self.left.append([(1, 0), (0, 1)])
                self.right.append([(1, 0), (0, 1)])
        assert sum(map(len, self.left)) == expected

    def scalar(self, f):
        vals = {}
        for (k, *tail), c in f.to_dict().items():
            assert not any(tail)
            vals[k] = c
        return fmpq_poly([vals.get(j, 0) for j in range(max(vals, default=0)+1)])

    def inverse(self, f):
        d, u, _ = self.scalar(f).xgcd(self.ph)
        assert d == 1
        a = sum(v*self.z**i for i, v in enumerate(u.coeffs()))
        assert (a*f) % self.phi == 1
        return a

    @cache
    def term(self, j, h, l):
        M = [[self.zero, self.zero], [self.zero, self.zero]]
        for i, (e, (u, v)) in enumerate(zip(self.angles, self.moves)):
            for s in (0, 1):
                b = s ^ (i >= self.n)
                r = self.units[e*j*(1-2*s) % self.m]
                M[s][b] = M[s][b] + r*u**h*v**l/(factorial(h)*factorial(l))
                u, v = v, u
        return M

    def polynomials(self, D):
        for j in range(self.m):
            for R in self.right[j]:
                table = {(0, 0): [self.zero+t for t in R]}
                for d in range(1, D+1):
                    for h in range(d+1):
                        l = d-h
                        k = (j+h-l) % self.m
                        g = [self.zero, self.zero]
                        for i in range(h+1):
                            for t in range(l+1):
                                if i+t == 0:
                                    continue
                                w = vec(self.term((k-i+t) % self.m, i, t),
                                        table[h-i, l-t])
                                g = [a+b for a, b in zip(g, w)]
                        table[h, l] = [(-u) % self.phi for u in vec(self.solve[k], g)]
                        for a, b in self.left[k]:
                            f = (a*g[0]+b*g[1]) % self.phi
                            if f:
                                yield d, f

    def codimension(self, polys, degree):
        # The modular computation gives an upper bound on codimension.
        p = 1531
        assert all(p % i for i in range(2, isqrt(p)+1))
        w = 885 if self.m == 6 else 1451
        assert int(self.ph(w)) % p == 0
        pos = {a: i for i, a in enumerate(words(range(6), degree))}
        rows = []
        for d, f in polys:
            c = {}
            for (k, *v), t in f.to_dict().items():
                a = tuple(i for i, j in enumerate(v) for _ in range(j))
                assert len(a) == d
                u = int(t.p)*pow(int(t.q), -1, p)*pow(w, k, p)
                c[a] = (c.get(a, 0) + u) % p
            for h in words(range(6), degree-d):
                row = [0]*len(pos)
                for a, v in c.items():
                    row[pos[tuple(sorted(h+a))]] = v
                rows.append(row)
        r = nmod_mat(rows, p).rank()
        print("rows", len(rows), "columns", len(pos), "rank", r,
              "codim <=", len(pos)-r, flush=True)
        return len(pos)-r

    def two_planes(self, polys):
        x, y, a, b, c, d = self.v
        z = self.z
        e = self.angles[-1]
        for _, f in polys:
            assert not f.compose(z, self.zero, self.zero, a, b, a, b) % self.phi
            assert not f.compose(z, self.zero, self.zero, a, b,
                                 self.units[e]*a, self.units[-e]*b) % self.phi

    def jets(self, polys):
        z = self.z
        x, y, u, v, s, t = self.v
        a = self.units[self.angles[3]]
        R = self.units[2]
        b = 1-self.units[-2]
        pivots = {}
        for d, f in polys:
            F = f.compose(z, x, y, v+a*s-a*u, s, v+a*s, s-u) % self.phi
            row = {}
            for (k, i, j, h, l, g, last), val in F.to_dict().items():
                ind = (i, j, h, l)
                assert last == 0 and g+sum(ind) == d and sum(ind) >= 2
                if sum(ind) == 2:
                    row[ind] = row.get(ind, self.zero) + val*z**k
            # Eliminate the four-variable quadrics over Q[z]/Phi_18.
            while row:
                pos = min(row)
                if pos not in pivots:
                    inv = self.inverse(row[pos])
                    pivots[pos] = {k: v0*inv % self.phi for k, v0 in row.items()}
                    break
                b0 = row[pos]
                for k, v0 in pivots[pos].items():
                    w = (row.get(k, self.zero)-b0*v0) % self.phi
                    if w:
                        row[k] = w
                    else:
                        row.pop(k, None)
            for i, L in enumerate((a, self.units[-self.angles[3]])):
                J = F.compose(z, b*t, (R-1)*L*t,
                              t if i == 0 else u, t if i else v, s, t)
                assert not (J % self.phi) % (t**2)
        print("transverse rank", len(pivots))
        assert len(pivots) == 5


def main():
    assert __debug__
    for direct, reflected in [([0, 1, 2, 4], [0]), ([0, 2, 4], [0, 3])]:
        print(6, direct, reflected)
        B = Blocks(6, direct, reflected)
        assert B.codimension(list(B.polynomials(2)), 4) < 15
    for c in (3, 9):
        print(18, [0, 2, 16], [0, c])
        B = Blocks(18, [0, 2, 16], [0, c])
        polys = list(B.polynomials(4))
        B.two_planes(polys)
        assert B.codimension(polys, 7) == 16
    for c in (9, 11, 13, 15, 17):
        print(18, [0, 2, 16, c], [0])
        B = Blocks(18, [0, 2, 16, c], [0])
        polys = list(B.polynomials(5))
        B.jets(polys)
        assert B.codimension(polys, 8) == 34


if __name__ == '__main__':
    main()
