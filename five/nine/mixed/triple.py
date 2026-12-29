"""The small m exceptions to the common centre lemma. Requires python-flint."""
from itertools import combinations, combinations_with_replacement
from math import gcd
from flint import fmpq_poly, nmod_mat
from schur import Blocks, vec


def linear(m):
    p = 1531
    a = pow(1451, 18//m, p)
    ix = list(range(1, m, 3))
    units = [i for i in ix if gcd(i, m) == 1]
    assert len(units) == 3
    assert (pow(a, 6, p)+(1 if m == 9 else -1)*pow(a, 3, p)+1) % p == 0
    passed = []
    for h, l in combinations(ix, 2):
        def coeff(j, u):
            return (pow(a, j, p) - pow(a, u*h, p)) * (
                pow(a, j, p) - pow(a, u*l, p)) * pow(a, -j, p) % p
        # Minus block with j,k negated is identical.
        def rank(t):
            matrix = [[sum(b*coeff(j, u) for u, b in zip(units, t)
                           if (j+u-k-1) % m == 0) % p for j in ix] for k in ix]
            return nmod_mat(matrix, p).rank()
        if max(rank(t) for t in [(1, 1, 0), (1, 3, 7), (1, 31, 1)]) <= len(ix)-2:
            passed.append((h, l))
    print("linear", m, "pairs", len(ix)*(len(ix)-1)//2, "remaining", passed)
    assert passed == ([] if m == 9 else [(1, 10), (4, 13), (7, 16)])


class Triple(Blocks):
    def __init__(self, h):
        super().__init__(18, [0, 1, 7, 13], [0], expected=12)
        D, E, H = self.v[:3]
        moves = [(self.zero, self.zero)]
        for e in (1, 7, 13):
            moves.append((D + H*self.units[e] + self.units[(-h-e+1) % 18],
                          E - H*self.units[-e] - self.units[(h+e-1) % 18]))
        self.moves = moves + [(self.zero, self.zero)]
        # The cached constant terms are independent of these translations.
        self.singular = [j for j in range(18) if self.left[j]]

    def add(self, out, k, v):
        a = out.get(k, [self.zero, self.zero])
        out[k] = [(x+y) % self.phi for x, y in zip(a, v)]

    def act(self, out, source, degree):
        for j, f in source.items():
            for l in range(degree+1):
                k = (j+degree-2*l) % 18
                self.add(out, k, vec(self.term(j, degree-l, l), f))

    def projected(self, k, g):
        a, b = self.left[k][0]
        return (a*g[0]+b*g[1]) % self.phi

    def equations(self):
        piv = {}
        for j in self.singular:
            g = {}
            self.act(g, {j: self.right[j][0]}, 1)
            for k, v in g.items():
                if not self.left[k]:
                    continue
                q = self.projected(k, v)
                if q:
                    assert k not in piv
                    piv[k] = j, self.inverse(q)
        used = {j for j, _ in piv.values()}
        assert len(used) == len(piv) == 8
        for source in sorted(set(self.singular)-used):
            X = [{source: self.right[source][0]}]
            for n in range(1, 4):
                g = {}
                for i in range(1, n+1):
                    self.act(g, X[n-i], i)
                adjust = {}
                for k in self.singular:
                    if k not in g:
                        continue
                    q = self.projected(k, g[k])
                    if not q:
                        continue
                    if k not in piv:
                        yield q
                    else:
                        j, inv = piv[k]
                        adjust[j] = [(-q*inv*v) % self.phi for v in self.right[j][0]]
                self.act(g, adjust, 1)
                for j, v in adjust.items():
                    self.add(X[-1], j, v)
                assert all(not self.projected(k, g[k]) for k in piv if k in g)
                X.append({k: [(-v) % self.phi for v in vec(self.solve[k], u)]
                          for k, u in g.items()})

    def contradiction(self, extra):
        # Sparse exact elimination over Q[z]/Phi_18.  The constant term
        # is deliberately the last possible pivot.
        basis = {}
        for d in range(extra+1):
            for f in self.polys:
                for add in combinations_with_replacement(range(3), d):
                    row = {}
                    for (j, *ind), t in f.to_dict().items():
                        assert not any(ind[3:])
                        key = tuple(sorted(add+tuple(i for i in range(3)
                                                     for _ in range(ind[i]))))
                        row[key] = row.get(key, fmpq_poly([])) + fmpq_poly([0]*j+[t])
                    while row:
                        pos = max(row, key=lambda a: (len(a), a))
                        if pos == ():
                            assert row[pos]
                            return len(basis), d
                        if pos not in basis:
                            g, inv, _ = row[pos].xgcd(self.ph)
                            assert g == 1
                            basis[pos] = {k: v*inv % self.ph for k, v in row.items()}
                            break
                        a = row[pos]
                        for key, v in basis[pos].items():
                            r = (row.get(key, fmpq_poly([]))-a*v) % self.ph
                            if r:
                                row[key] = r
                            else:
                                row.pop(key, None)
        raise AssertionError("no nonzero constant")


if __name__ == '__main__':
    assert __debug__
    linear(9)
    linear(18)
    for h in (1, 4, 7):
        T = Triple(h)
        T.polys = list(T.equations())
        n, d = T.contradiction(4)
        print("h", h, "equations", len(T.polys), "pivots", n, "extra", d, "constant found")
