#!/usr/bin/env python3
"""Five copies with a genuine rotation partner. Only the standard library.

The proof uses omega^2-omega+1=0. Each 2x2 calculation below is carried
out either over Z[omega] or in a finite field. R is an indeterminate.
See 五等分的旋转伙伴.md for what is and is not certified.
"""
from __future__ import annotations
from itertools import combinations_with_replacement
from functools import cache
from math import gcd, isqrt


# (singular residue, #direct, three angle exponents of (R,omega))
CASES = {
    "A10": (2, 4, ((0, 1), (0, 2), (0, 0))),
    "A13": (2, 4, ((0, 1), (0, 2), (0, 3))),
    "A20": (2, 4, ((0, 1), (0, 5), (0, 0))),
    "A23": (2, 4, ((0, 1), (0, 5), (0, 3))),
    "A3":  (1, 4, ((0, 3), (1, 2), (0, 5))),
    "B1":  (1, 3, ((0, 2), (0, 0), (1, 5))),
    "B2":  (1, 3, ((0, 3), (0, 5), (0, 1))),
    "C":   (1, 2, ((0, 5), (0, 1), (1, 0))),
}
MON = list(combinations_with_replacement(range(6), 2))
PAIR = {p: i for i, p in enumerate(MON)}
P = 757
ROOT = 28
MAXD = 8


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


class E(tuple):
    """E(a,b) denotes a+b*omega."""
    def __new__(cls, a=0, b=0):
        return tuple.__new__(cls, (a, b))

    def __mul__(self, k):
        a, b = self
        if isinstance(k, E):
            c, d = k
            return E(a*c-b*d, a*d+b*c+b*d)
        return E(a*k, b*k)

    __rmul__ = __mul__

    def __add__(self, k):
        a, b = self
        if isinstance(k, E):
            return E(a+k[0], b+k[1])
        return E(a+k, b)

    __radd__ = __add__

    def __neg__(self):
        return E(-self[0], -self[1])

    def __sub__(self, k):
        return self+(-k)

    def __rsub__(self, k):
        return k+(-self)

    def __pow__(self, n):
        require(n >= 0, "Negative power")
        out = E(1)
        for _ in range(n):
            out *= self
        return out

    def __bool__(self):
        return any(self)

    def conjugate(self):
        return E(self[0]+self[1], -self[1])


def direction(name, R):
    q = E(0, 1)
    z = 1-q
    u = {
        "A10": (z, 1+z, 0), "A13": (z, 1+z, 2),
        "A20": (z, q, 0),   "A23": (z, q, 2),
        "A3": (2, 1+z, q),  "B1": (1+z, 0, q),
        "B2": (2, q, z),    "C": (q, z, 0),
    }[name]
    v = tuple(R*i for i in u)+tuple(i.conjugate() for i in u)
    w = {"A10": (R, 0, 0, 1, 0, 0),
         "A20": (R, 0, 0, 0, 1, 0),
         "B1": (0, 0, R, 0, 0, 1),
         "C": (R, 0, 0, 0, 1, 0)}.get(name)
    return v, w


# 2 by 2 matrices are row-major tuples.
def mul(A, B):
    a, b, c, d = A
    x, y, z, t = B
    return (a*x+b*z, a*y+b*t, c*x+d*z, c*y+d*t)


def act(A, v):
    a, b, c, d = A
    return a*v[0]+b*v[1], c*v[0]+d*v[1]


def adj(A):
    a, b, c, d = A
    return d, -b, -c, a


def det(A):
    a, b, c, d = A
    return a*d-b*c


def left(A):
    return (A[2], -A[0])


def right(A):
    return (A[1], -A[0])


def dot(w, v):
    return w[0]*v[0]+w[1]*v[1]


def row(w, A):
    a, b, c, d = A
    return w[0]*a+w[1]*c, w[0]*b+w[1]*d


def cell(name, t, q, x, j, step):
    """M, plus the coefficients of the six variables in the +1 derivative.

    Multiply all blocks by x * t**abs(step) to clear denominators.
    On the conjugate side, exchange variables and use q^-1, t^-1.
    This reversal is performed later on the completed equations.
    """
    _, n, extra = CASES[name]
    A = [0]*4
    U = [[0]*4 for _ in range(6)]
    for i, (r, b) in enumerate(((0, 0), (1, 0))+extra):
        y = int(i >= n)
        h = x**(1+r)*t**(abs(step)+r*step)*q**((j*b) % 6)
        k = x**(1-r)*t**(abs(step)-r*step)*q**((-j*b) % 6)
        A[y] += h
        A[3-y] += k
        if i >= 2:
            U[i-2][y] = h
            U[i+1][3-y] = k
    return tuple(A), U


def mul_linear(z, i):
    out = [0]*len(MON)
    for j, f in enumerate(z):
        out[PAIR[min(i, j), max(i, j)]] += f
    return out


def swap(v):
    return v[3:]+v[:3]


def quadratic(c0, U, V, W, B, m, H, k, mixed=False):
    """W times the second derivative minus the two first-order paths.

    c0 is the coefficient multiplying the direct term. U is the list of
    first-order coefficient matrices at the starting frequency. B,H map
    the first-order data to the terminal row (one row per variable).
    """
    d = [dot(W, act(T, V)) for T in U]
    cols = [act(T, V) for T in U]
    out = []
    for i, j in MON:
        s = 0
        for a, b in ([(i, j)] if i == j else [(i, j), (j, i)]):
            if (b == (a+3) % 6 if mixed else b == a):
                s += c0*d[a]
            s -= m*dot(B[a], cols[b])
            if mixed:
                s -= k*dot(H[a], cols[(b+3) % 6])
        out.append(s)
    return out


def schur(cell_at, L):
    for j in (L, -L):
        M, U = cell_at(j, 0)
        A, Am = cell_at(j+1, 1)
        B, Bm = cell_at(j-1, -1)
        a, b = det(A), det(B)
        W, V = left(M), right(M)
        path = [row(W, mul(T, adj(A))) for T in swap(Am)]
        back = [row(W, mul(T, adj(B))) for T in Bm]
        yield quadratic(a*b, U, V, W, path, b, back, a, True)
        if (j+2) % 6 in (L, 6-L):
            W2 = left(cell_at(j+2, 2)[0])
            path = [row(W2, mul(T, adj(A))) for T in Am]
            yield quadratic(a, U, V, W2, path, 2, None, 0)


def sources(cell_at, L):
    for j in (L, -L):
        W = left(cell_at(j, 1)[0])
        base, U = cell_at(j-1, 0)
        p = act(adj(base), (1, 1))
        lin = [dot(W, act(T, p)) for T in U]
        for i in range(6):
            yield mul_linear(lin, i)
        W = left(cell_at(j, 2)[0])
        A, Am = cell_at(j-1, 1)
        base, U = cell_at(j-2, 0)
        p = ((1, 0) if (j-2) % 6 in (L, 6-L)
             else act(adj(base), (1, 1)))
        path = [row(W, mul(T, adj(A))) for T in Am]
        yield quadratic(det(A), U, p, W, path, 2, None, 0)


def forms(name, t, q, xs=(1, 2, 3, 4, 5, 6, 7, 8)):
    L = CASES[name][0]
    for x in xs:
        def get(j, step):
            return cell(name, t, q, x, j, step)
        yield from schur(get, L)
    yield from sources(lambda j, step: cell(name, t, q, 1, j, step), L)


CONJ = [PAIR[min((i+3) % 6, (j+3) % 6),
             max((i+3) % 6, (j+3) % 6)] for i, j in MON]


def test_directions(name):
    # Degree <= 8 in t, and <= 10 after substitution of v(t).
    for R in range(1, MAXD+4):
        v, w = direction(name, R)
        col = [v[i]*v[j] for i, j in MON]
        if w:
            tangent = [v[i]*w[j]+v[j]*w[i] for i, j in MON]
        for idx, h in enumerate(forms(name, R, E(0, 1))):
            result = sum(a*b for a, b in zip(h, col))
            require(not result, ("form", name, R, idx, result))
            if w:
                result = sum(a*b for a, b in zip(h, tangent))
                require(not result, ("tangent", name, R, idx, result))
        # Under inversion and the swap z<->conj(z), the candidate line
        # goes to itself, and its tangent plane also goes to itself.
        if w:
            conjw = tuple(i.conjugate() for i in swap(w))
            aligned = tuple(i*R if j < 3 else i//R for j, i in enumerate(conjw))
            # aligned = R * swapped w evaluated at 1/R.
            for h in forms(name, R, E(0, 1)):
                result = sum(a*(v[i]*aligned[j]+v[j]*aligned[i])
                             for a, (i, j) in zip(h, MON))
                require(not result, ("conjugate tangent", name, R, result))


def field_forms(name, t, xs):
    pos = list(forms(name, t, ROOT, xs))
    neg = list(forms(name, pow(t, -1, P), (1-ROOT) % P, xs))
    return [[v % P for v in a] for a in pos] + [
        [a[k]*pow(t, MAXD, P) % P for k in CONJ] for a in neg]


def pivots(table):
    rows, cols, basis = [], [], []
    for i, h in enumerate(table):
        for k, r in zip(cols, basis):
            if h[k]:
                h = [(a-h[k]*b) % P for a, b in zip(h, r)]
        if any(h):
            j = next(k for k, a in enumerate(h) if a)
            rows.append(i)
            cols.append(j)
            inv = pow(h[j], -1, P)
            basis.append([a*inv % P for a in h])
    return rows, cols


def minor(table, rows, cols):
    sub = [[table[i][j] for j in cols] for i in rows]
    acc = 1
    for i, row0 in enumerate(sub):
        k = next((j for j in range(i, len(rows)) if sub[j][i]), None)
        if k is None:
            return 0
        if k != i:
            sub[k], sub[i] = sub[i], sub[k]
            acc = -acc
        row = sub[i]
        acc = acc*row[i] % P
        inv = pow(row[i], -1, P)
        for j in range(i+1, len(sub)):
            if sub[j][i]:
                h = sub[j][i]*inv % P
                for l in range(i+1, len(row)):
                    sub[j][l] = (sub[j][l]-h*row[l]) % P
    return acc


def interpolate(values):
    """Newton interpolation at 1,...,len(values) over the prime field."""
    f, basis = [0]*len(values), [1]
    for i in range(1, len(f)+1):
        u = values[0]
        for j, coeff in enumerate(basis):
            f[j] = (f[j]+u*coeff) % P
        values = [(b-a) % P for a, b in zip(values, values[1:])]
        basis = [((basis[j-1] if j else 0)-i*v)*pow(i, -1, P) % P
                 for j, v in enumerate(basis+[0])]
    return trim(f)


def at(f, t):
    x = 0
    for v in reversed(f):
        x = (x*t+v) % P
    return x


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def divmod_monic(a, b):
    require(b[-1] == 1, "not monic")
    v = list(a)
    d = len(v)-len(b)
    k = [0]*(d+1)
    for i in range(d, -1, -1):
        c = k[i] = v[i+len(b)-1]
        for j, p in enumerate(b):
            v[i+j] = (v[i+j]-c*p) % P
    return k, trim(v)


@cache
def cyclo(n):
    a = [-1 % P]+[0]*(n-1)+[1]
    for d in range(1, n):
        if n % d == 0:
            a, rem = divmod_monic(a, cyclo(d))
            require(not rem, ("cyclo", n, d))
    return a


def verify_minor(name):
    # It suffices to use a few x values to exhibit one nonzero minor.
    rank = 19 if direction(name, 1)[1] else 20
    for length in range(1, 9):
        xs = tuple(range(1, length+1))
        rows, cols = pivots(field_forms(name, 13, xs))
        if len(rows) == rank:
            break
    require(len(rows) == rank, ("rank", name, rank, len(rows)))
    D = rank*MAXD
    vals = [minor(field_forms(name, k, xs), rows, cols)
            for k in range(1, D+2)]
    f = interpolate(vals)
    require(f and all(at(f, k) == y for k, y in enumerate(vals, 1)),
            ("interpolation", name))
    require(at(f, 401) == minor(field_forms(name, 401, xs), rows, cols),
            ("additional evaluation", name))
    # Only n coprime to 210 with 2*phi(n)>n+8 need testing.
    for n in range(11, 2*D+1, 2):
        if gcd(n, 210) == 1 and len(cyclo(n)) <= len(f):
            require(divmod_monic(f, cyclo(n))[1], ("cyclotomic factor", name, n))
    return (name, length, rank, len(f)-1)


def small_angles():
    """For |1+Y+Z|=2 test a superset using Phi_60 modulo P."""
    found = set()
    for i in range(60):
        for j in range(60):
            f = [0]*60
            f[0] = -1
            for d in (i, j, i-j):
                f[d % 60] += 1
                f[-d % 60] += 1
            if not divmod_monic(f, cyclo(60))[1]:
                found.add((i, j))
    expected = {(10, 20), (10, 50), (20, 10), (40, 50), (50, 10), (50, 40)}
    require(found == expected, ("small angles", found))
    q = E(0, 1)
    for i, j in found:
        s = 1+q**(i//10)+q**(j//10)
        require(s*s.conjugate() == E(4), ("small angles", i, j))


def check():
    require(all(P % i for i in range(2, isqrt(P)+1)), "composite modulus")
    require((ROOT*ROOT-ROOT+1) % P == 0, "not a sixth root")
    small_angles()
    rows = []
    for name in CASES:
        test_directions(name)
        rows.append(verify_minor(name))
    return rows


if __name__ == "__main__":
    print("case  x_count  rank  degree_mod_757")
    for key, count, rank, degree in check():
        print(f"{key:4}  {count:7}  {rank:4}  {degree:14}")
