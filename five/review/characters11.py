"""Exhaust the *finite* character lists for p=11, without the project's algebra code.

The analytic bounds on m,h in the papers are prerequisites. This checks the two
different lists of eight types, including the choices of real phases, after
those bounds. It makes no search cutoff for any other branch.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd

# z=exp(2*pi*i/66), r=z^6, eta=z^11, z=r^2/eta.
# r^i eta^j (0<=i<10, 0<=j<2) is a rational basis of Q(z).
# Encode 20 signed coefficients in radix 128. Only sums of at most
# 17 signed monomials occur, so the encoding detects zero exactly.
def root(k):
    i = 2*k % 11
    j = (-k) % 6
    a = 128**i if i != 10 else -sum(128**l for l in range(10))
    b = 128**10
    return a * (1,b,b-1,-1,-b,1-b)[j]


Z = [root(k) for k in range(66)]
R = tuple(range(6,66,6))
def powers(angles,j):
    return sum(Z[a*j%66] for a in angles)


def norm2(angles,j):
    return sum(Z[(a-b)*j%66] for a in angles for b in angles)


def singular(a,b,j):
    return norm2(a,j)==norm2(b,j)


def triangle(angles):
    return any(powers(t,1)==0 for t in combinations(angles,3))


def test(cond,info):
    if not cond:
        raise AssertionError(info)


def flip(w):
    return tuple(sorted(x%66 for x in w))


def mirror_key(sign, coeff):
    a,b,c = coeff
    return (sign, flip((a,b,c)) if sign==1 else (*flip((a,b)), c%66))


def mirror():
    # Theorem 30, section IV. Index 1 or 2 suffices by conjugacy of
    # characters of the same order. In order 33 all exponents are even.
    templates = {}
    for r in R:
        lines = [(33,11+r,-11+r),(11,-11,33+r),(11,-11,r),
                 (11,22,33+r),(11,22,r),(33,11+r,22),(22,r,11-r),
                 (11+r,-11+r,-r)]
        for i,w in enumerate(lines):
            for s in [1,-1]:
                key = mirror_key(1 if i<5 else -1,tuple(s*x for x in w))
                test(templates.setdefault(key,i)==i, ('ambiguous',key))
    used = set()
    for m in (33,66):
        count = Counter()
        for eps in (1,-1):
            ww = range(0,66,66//m)
            seq = (combinations_with_replacement(ww,3) if eps==1 else
                   ((x,y,z) for x,y in combinations_with_replacement(ww,2) for z in ww))
            for x,y,z in seq:
                if gcd(66,x,y,z)!=66//m:
                    continue
                a,b = ((0,x,y,z),(0,)) if eps==1 else ((0,x,y),(0,-z))
                def C(j):
                    return Z[x*j%66]+Z[y*j%66]+eps*Z[z*j%66]
                count['tested']+=1
                if not any(C(j) and not C(11*j) and singular(a,b,j) for j in (1,2)):
                    continue
                count['exceptional']+=1
                if any(singular(a,b,j) and (C(j) or not powers(a,j)) for j in (11,33,55)):
                    count['odd length']+=1
                    continue
                if eps==1 and triangle(a):
                    count['triangle']+=1
                    continue
                key = mirror_key(eps,(x,y,z))
                test(m==66 and key in templates,(m,key))
                used.add(key)
                count[templates[key]]+=1
        print('mirror',m,dict(count))
    test(used==set(templates),('mirror coverage',set(templates)-used))


def rotation_key(a,b):
    # Swap the two partners, conjugate the frame, and rotate the polygon
    # by an 11th root. The latter adds an arbitrary multiple of 6 to
    # every reversed coefficient (multiplication by 2 permutes mod 11).
    return min((flip(tuple(s*(v-u) for v in a)),flip(tuple(s*v+t for v in b)))
               for u,s,t in product(a[:2],(1,-1),range(0,66,6)))


def rotation():
    # Theorem P. Work with the ordered pair of partners first; sorting is
    # for comparison only, and preserves all copies of repeated coefficients.
    templates = {}
    for r in R:
        lines = [((33,r+22),(-11,)),((33,),(-11,11)),
                 ((22,),(-11,-r)),((),(-11,11,r)),
                 ((11,22),(0,)),((11,22),(33,)),
                 ((11,-11),(0,)),((11,-11),(33,))]
        for i,(x,y) in enumerate(lines):
            key = rotation_key((0,r,*x),y)
            test(templates.setdefault(key,i)==i,('ambiguous',key))
    used = set()
    for m in (33,66):
        count = Counter()
        for r,x,y in product(R,range(0,66,66//m),range(0,66,66//m)):
            if gcd(66,r,x,y)!=66//m:
                continue
            for a,b in [((0,r,x,y),(0,)),((0,r,x),(0,y)),((0,r),(0,x,y))]:
                count['tested']+=1
                jj = [i for i in (1,2) if singular(a,b,i)]
                if not jj:
                    continue
                count['primitive R']+=1
                if m==33:
                    test(len(a)==4 and triangle(a),(m,a,b))
                    continue
                test(len(jj)==1,('two orders',a,b))
                j = jj[0]
                test([k for k in range(66) if singular(a,b,k)]==
                     [k for k in range(66) if k%6 in (j,6-j)],(a,b,'modes'))
                # The phase of the reversed placements is not assumed to be
                # in mu_66. Solve for its (11*j)th power. There must be 11*j
                # distinct roots exhibited here, exhausting all complex roots.
                test(powers(b,11*j)!=0,(a,b,j,'rank'))
                shifts=[i for i in range(66)
                        if powers(a,11*j)==powers([v+i for v in b],-11*j)]
                test(len(shifts)==11*j,(a,b,j,shifts))
                # Keep one representative for each phase modulo frame rotation.
                phases = {rotation_key(a,tuple(v+i for v in b)) for i in shifts}
                test(len(phases)==j,(a,b,j,phases))
                for key in sorted(phases):
                    test(key in templates,(m,a,b,j,key))
                    count[templates[key]]+=1
                    used.add(key)
        print('rotation',m,dict(count))
    test(used==set(templates),('rotation coverage',set(templates)-used))


if __name__=='__main__':
    mirror()
    rotation()
    print('both exceptional lists covered')

