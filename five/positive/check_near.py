"""Standalone integer verifier for the eleven neighborhoods in §6.

With --uniform, verify four families of eleven neighborhoods with only
the universal conditions, without a gap bound or a special angle relation.

Uses Python >= 3.10 with its standard library. No C++ output, geometry search,
floating point, or LP solver is needed. Labels are tuples (i,j,e) with
angular coordinate i*a-j*b, and e=1 for P and e=-1 for M.
"""
import argparse
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from math import factorial
from collections import Counter

CASES = [(0, 1, t) for t in range(4, 10)] + [
    (1, 1, 5), (1, 1, 6), (1, 4, 10), (2, 2, 2), (2, 2, 9)]
PAIRS = ((0,1), (1,1), (1,4), (2,2))
UNIFORM = [(a,b,t) for (a,b) in PAIRS for t in range(11)]
U = 2**26
R = 7
CERT = Path(__file__).with_name('logs') / 'near.proof'
WIDE = CERT.with_name('uniform.proof')


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def angle():
    # Machin's identity. atan(1/d) lies between the consecutive sums.
    def pair(d):
        x = sum(F((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(10))
        return x, x + F(1, 21*d**21)
    a, b = pair(5)
    c, d = pair(239)
    lo, hi = 16*a - 4*d, 16*b - 4*c
    check(3 < lo < hi < F(22, 7) and hi-lo < F(1,10**13), "pi")
    return lo, hi-lo


PI, ERROR = angle()


@cache
def cos22(n):
    """Return an integer within 1 of U*cos(n*pi/22)."""
    k = abs((n+22) % 44-22)
    if k > 11:
        return -cos22(22-k)
    x = PI*k/22
    p = sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(11))
    z = round(U*p)
    check(abs(z-U*p)+U*(ERROR+x**22/factorial(22)) < 1, ("cos", n))
    return z


def normal(n):
    return cos22(2*n), cos22(11-2*n)  # unit vector at n*pi/11


S = normal(1)[1]


def box(i, s, b=0):
    return tuple(s*U*int(i==j) for j in range(6)) + (b*U,)


def lift(i, j, s, u=0):
    """s*(i*alpha-j*beta+u*theta) <= 0."""
    return (0, 0, 0, s*i*U, -s*j*U, s*u*U, 0)


def hits(col):
    i, j, e = col
    return ((i+e, j, e), (i, j+e, e), (i, j, -e))


def labels(row):
    i, j, e = row
    return ((i-e, j, e), (i, j-e, e), (i, j, -e))


def length(i, j):
    return max(abs(i), abs(j), abs(i+j))


def wrap(n):
    return (n+5) % 11 - 5


class Model:
    """One nominal triple. Anchor None is the Y root, -2..2 are X roots."""
    def __init__(self, triple, uniform=False):
        self.uniform = uniform
        self.a, self.b, self.t = triple
        rows = [box(i, s, -1) for i in range(6) for s in (1,-1)]
        rows.append(box(0,-1))
        if uniform:
            # Just a>0 and b>1. No requirement on either displacement sign
            # away from the corresponding boundary of the angle domain.
            if self.a==0:
                rows.append(box(3,-1))
            if self.b==1:
                rows.append(box(4,-1))
        else:
            rows += [box(3,1 if self.b==4 else -1), box(4,-1)]
        if self.a == self.b:
            rows.append(lift(1,1,1))
        if not uniform and self.b == 4:
            rows += [lift(5,-7,s) for s in (1,-1)]
        for g in range(-2,3):
            x,y = normal(2*g)
            rows.append((-U if uniform or self.a==0 else 0,-x,-y,0,0,0,-16))
            rows.extend(self.project(g, (0,0,1)))
        self.rows = tuple(rows)

    def project(self, root, col):
        i, j, e = col
        chi = int(root is not None)
        g = root or 0
        for da, db, dt in ((1,0,0),(0,-1,0),(0,0,0),(0,0,-1)):
            x, y, z = e*i+da, -e*j+db, e*chi+dt
            k = e*g + x*self.a + y*self.b + z*self.t
            f = abs(x)+abs(y)+abs(z)
            check(f<=18, (root, col, f))
            allowance = (2*U*f*(f+3)+671)//672 + 128
            for sign in (-1,1):
                cx, sx = normal(2*k+sign)
                cy, sy = normal(2*e*g+sign)
                # Terminal displacement less initial displacement.
                p, q, r = (0, cx, sx) if dt else (cx, 0, 0)
                if chi:
                    q -= cy
                    r -= e*sy
                else:
                    p -= cy
                yield (p,q,r,sign*S*x,sign*S*y,sign*S*z,-allowance)

    def cannot_vanish(self,i,j):
        return (i-j)%6 != 0 or (self.a==self.b and i==j!=0) or ((i==0) != (j==0))

    @cache
    def column(self, root, col):
        """None means impossible. All other columns require the listed rows."""
        i,j,e = col
        check(e in (1,-1) and length(i,j)<=R+1, col)
        s = i*self.a-j*self.b
        conditions = []
        if root is None:
            for u,v,_ in hits(col):
                n = wrap(u*self.a - v*self.b)
                if n==0:
                    if self.cannot_vanish(u,v):
                        return None
                    conditions.extend(lift(u,v,q) for q in (-1,1))
                elif abs(n)==1:
                    conditions.append(lift(u,v,-n))
            if not self.uniform and (self.a,self.b) in ((2,2),(1,4)):
                n = wrap(e*s-self.t)
                if abs(n)<2:
                    return None
                if abs(n)==2:
                    conditions.append(lift(e*i,e*j,-n//2,-1))
        elif e==1 and not wrap(s) and self.cannot_vanish(i,j):
            return None
        return tuple(conditions) + tuple(self.project(root,col))


def possible(root, allowed, max_nodes=None):
    """Check the equations on the abstract index lattice, without folding.
    Search budget is for generation only. The proof checker has none.
    """
    todo = {(0,0,1),(0,0,-1)}
    used = set()
    count = 0

    def place(col, need, have):
        new = set(hits(col))
        partners = {(i,j,-e) for i,j,e in new if length(i,j) <= R}
        return (need | partners) - (have | new), have | new

    def search(need, have):
        nonlocal count
        count += 1
        if not need or (max_nodes is not None and count > max_nodes):
            return True
        best = None
        for r in sorted(need, key=lambda t:(length(*t[:2]), t)):
            options = [q for q in labels(r) if have.isdisjoint(hits(q)) and allowed(q)]
            if not options:
                return False
            if best is None or len(options) < len(best):
                best = options
                if len(best)==1:
                    break
        return any(search(*place(q,need,have)) for q in best)

    if root is not None:
        todo,used = place((0,0,1),todo,used)
    return search(todo,used)


def verify_leaf(rows, pairs):
    check(0<len(pairs)<=7, "certificate size")
    acc = [0]*7
    for i, mu in pairs:
        check(0<=i<len(rows) and mu>0, (i,mu))
        for j,a in enumerate(rows[i]):
            acc[j] += a*mu
    check(acc[6]>sum(map(abs,acc[:6])), ("weak certificate",acc))


def verify(path, uniform=False):
    cases = UNIFORM if uniform else CASES
    lines = iter(path.read_text(encoding='ascii').splitlines())
    stats = Counter()

    def read(key=None):
        tag, *nums = next(lines).split()
        check(key is None or tag==key, (tag,key))
        return tag, tuple(map(int,nums))

    def node(rows):
        tag, data = read()
        if tag=="F":
            check(len(data)%2==0, data)
            verify_leaf(rows, list(zip(data[::2],data[1::2])))
            stats["leaves"] += 1
            return
        if tag=="C":
            root, *terms = data
            check(-2<=root<=3 and len(terms)%3==0, data)
            if root==3:
                root = None
            cols = tuple(zip(terms[::3],terms[1::3],terms[2::3]))
            check(len(set(cols))==len(cols), "duplicate column")
            terms = [problem.column(root,col) for col in cols]
            check(None not in terms, "impossible alternative")
            def allowed(q):
                return q not in cols and problem.column(root,q) is not None
            check(not possible(root, allowed), ("invalid disjunction",root,cols))
            rules.append(terms)
            stats["rules"] += 1
        else:
            check(tag=="R" and len(data)==1 and 0<=data[0]<len(rules), data)
            terms = rules[data[0]]
        stats["splits"] += 1
        for block in terms:
            node(rows+block)

    for abc in cases:
        check(read("A")[1]==abc, ("neighborhood",abc))
        problem = Model(abc, uniform)
        rules = []
        for i in range(6):
            for sign in (-1,1):
                check(read("B")[1]==(i,sign), ("face",i,sign))
                stats["faces"] += 1
                node(problem.rows+(box(i,sign,1),))
        problem.column.cache_clear()
        print(*abc, len(rules), "rules, 12 faces verified")
    check(next(lines,None) is None, "extra records")
    print("checked", len(cases), "neighborhoods", *[f"{k}={v}" for k,v in stats.items()])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--uniform', action='store_true')
    parser.add_argument('file', type=Path, nargs='?')
    args = parser.parse_args()
    verify(args.file or (WIDE if args.uniform else CERT), args.uniform)
