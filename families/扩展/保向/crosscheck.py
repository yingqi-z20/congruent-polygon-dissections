"""Independent tests for the finite arithmetic in 乘子判据.md, Python 3.10+.

No imports from multiplier.py. Straight trial division and subgroup enumeration.
For small-index obstructions build the correlations from shift tables on the
actual additive residues, with cosets in arbitrary order. Only one modulus
is used, followed by exact integer enumeration.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import isqrt


def check(ok, value):
    if not ok:
        raise ArithmeticError(value)


def factor(n):
    if n < 1:
        raise ValueError(n)
    for d in range(2, isqrt(n)+1):
        if n % d == 0:
            return [d] + factor(n//d)
    return [n] if n > 1 else []


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def candidates(bound):
    # 1-r-s <= s*s-r*s-r*r <= s-r-1. Solve the first inequality for s
    # by bisection on s>r, then increase s until the upper bound fails.
    for r in range(3, bound, 2):
        if not prime(r):
            continue
        a, b = r, 2*r+1
        while b-a > 1:
            j = (a+b)//2
            if j*j-r*j-r*r >= 1-r-j:
                b = j
            else:
                a = j
        while b <= bound and b*b-r*b-r*r <= b-r-1:
            if prime(b):
                yield r, b
            b += 1


def powers(x, s):
    y = x % s
    if not y:
        raise ValueError((x,s))
    orbit = {1}
    while y != 1:
        orbit.add(y)
        y = (y*x) % s
    return orbit


def possible(r, s):
    # Compute y by taking representatives mod 2*r first, not by solving for j.
    q, p = s*s, r*r
    for target in (p, -p):
        residue = (q-target) * pow(s, -1, 2*r) % (2*r)
        seed = target + residue*s
        check((seed-q) % (2*r) == 0, seed)
        lower = max(-p, q-r*((q-1)//(r-1)))
        upper = min(p, q)
        yy = lower + (seed-lower) % (2*r*s)
        while yy <= upper:
            if target == p:
                yield None
            else:
                c = -yy
                g, H = 1, None
                for ell in factor(abs(c)):
                    orbit = powers(ell, s)
                    if (-1) % s in orbit:
                        g *= ell
                    else:
                        H = orbit if H is None else H & orbit
                if H:
                    h, v = len(H), abs(c)//g
                    index = (s-1)//h
                    check(index*h == s-1 and h % 2 == 1 and index % 2 == 0, (s,h))
                    u, sign = (p-c)//s, 1 if c > 0 else -1
                    check(p == u*s+c and u % 2 == 0, u)
                    # Loop over the odd coefficient itself, bounded by the norm.
                    data = []
                    for z in range(v-4*h, -v, -4*h):
                        if u+sign*g*z < 1:
                            continue
                        sx, ss = (v-z)//(4*h), (v*v-z*z)//(8*h)
                        if sx*sx > ss*(index//2):
                            continue
                        if index == 2 and isqrt(ss-sx*sx)**2 != ss-sx*sx:
                            continue
                        data.append((z,sx,ss))
                    if data:
                        yield H, index, data
            yy += 2*r*s


def coset_labels(s, H):
    # Assign pairs ±aH arbitrary signed labels ±1,...,±t.
    a, shifts = [0]*s, []
    for j in range(1,s):
        if a[j] == 0:
            shifts.append(j)
            for h in H:
                i = j*h % s
                a[i] = len(shifts)
                a[-i] = -len(shifts)
    check(a.count(0) == 1, 'nonzero labels')
    return a, shifts


def polys(s, H):
    labels, shifts = coset_labels(s, H)
    rows = []
    for delta in shifts:
        d = Counter()
        for j in range(s):
            l,r = labels[j], labels[(j+delta) % s]
            if l*r:
                d[tuple(sorted((abs(l)-1,abs(r)-1))), l*r>0] += 1
        check(sum(d.values()) == s-2, delta)
        rows.append(tuple((i,j,c,1 if sign else -1) for ((i,j),sign),c in d.items()))
    return rows


def scores(x, rows, odd):
    return (sum(v*v for v in x),
            *(sum(c*(a if odd else 1)*x[i]*x[j] for i,j,c,a in row) for row in rows))


def vanishes(s,H,data):
    rows = polys(s,H)
    t = len(rows)
    mod = 47
    index = defaultdict(list)
    for y in product(range(mod), repeat=t):
        index[tuple(a % mod for a in scores(y,rows,True))].append(y)
    for z, sx, ss in data:
        lim = isqrt(ss)
        for head in product(range(-lim,lim+1),repeat=t-1):
            x = head + (sx-sum(head),)
            if sum(a*a for a in x) > ss:
                continue
            left, *cross = scores(x,rows,False)
            target = (ss-left, *(-z*xi-c for xi,c in zip(x,cross)))
            yy = index.get(tuple(c % mod for c in target),())
            lim2 = isqrt(ss-left)
            for res in yy:
                boxes = [range(i - (i+lim2)//mod*mod,lim2+1,mod) for i in res]
                # Test all but the first two coordinates, whose sum of squares
                # is tabulated. Do not use signs of any character frequencies.
                if any(len(a) == 0 for a in boxes):
                    continue
                pairs = squares(boxes[0],boxes[1]) if t > 1 else None
                if t > 1:
                    for tail in product(*boxes[2:]):
                        rem = ss-left-sum(y*y for y in tail)
                        for first in pairs.get(rem,()):
                            if scores(first+tail,rows,True) == target:
                                return False
                elif any(scores(y,rows,True) == target for y in product(*boxes)):
                    return False
    return True


@cache
def squares(a,b):
    d = defaultdict(list)
    for x,y in product(a,b):
        d[x*x+y*y].append((x,y))
    return d


def main():
    hits = []
    total = 0
    for r,s in candidates(100_000):
        total += 1
        x, y = list(possible(r,s)), list(possible(s,r))
        if x and y:
            check(len(x)==len(y)==1 and x[0] is not None and y[0] is not None, (r,s))
            a,b = x[0], y[0]
            if b[1] < a[1]:
                hits.append((s,r,*b))
            else:
                hits.append((r,s,*a))
    print('narrow interval, then size tests:', total, len(hits))
    check((total,len(hits)) == (895,11), 'candidate counts')
    surviving = []
    for r,s,H,m,data in hits:
        print('equal pairs, conjugate pairs, index:', r,s,m,flush=True)
        if m > 6 or not vanishes(s,H,data):
            surviving.append(tuple(sorted((r,s))))
    print('retained after correlations:', surviving)
    check(surviving == [(5,7),(353,571)], 'correlations')
    # The only m=2 solution for the 25,49 orientation, including both signs.
    H,m,data = next(possible(5,7))
    check((m,data) == (2,[(-1,1,5)]), data)
    labels,_ = coset_labels(7,H)
    for sign in (-1,1):
        W = [-1] + [2*(1+2*sign*u) for u in labels[1:]]
        f = [u+2 for u in W]
        check(sum(f)==25 and f[0]==1 and all(f[i]*f[-i]==0 for i in range(1,7)), f)
    print('central five-term block excludes (5,7)')
    for r,s in [(353,571),(571,353)]:
        p = r*r+s*s-r
        check(len(set(factor(p))) > 1 and p % r and p>r, p)
        print('alternative split:', r,p,factor(p))


if __name__ == '__main__':
    main()
