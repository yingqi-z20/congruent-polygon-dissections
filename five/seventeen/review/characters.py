# Specialized from five/thirteen/review/characters.py for the order 102 exceptions.
"""Exhaust the *finite* character lists for p=17, without the project's algebra code.

The analytic bounds on m,h in the papers are prerequisites. This checks the two
different lists of eight types, including the choices of real phases, after
those bounds. It makes no search cutoff for any other branch.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd

# z=exp(2*pi*i/102), r=z^6, eta=z^17, z=r^3/eta.
# r^i eta^j (0<=i<16, 0<=j<2) is a rational basis of Q(z).
# Encode 32 signed coefficients in radix 128. Only sums of at most
# 17 signed monomials occur, so the encoding detects zero exactly.
def root(k):
    i = 3*k % 17
    j = -k % 6
    a = 128**i if i != 16 else -sum(128**l for l in range(16))
    b = 128**16
    return a * (1,b,b-1,-1,-b,1-b)[j]


Z = [root(k) for k in range(102)]
R = tuple(range(6,102,6))
def powers(angles,j):
    return sum(Z[a*j%102] for a in angles)


def norm2(angles,j):
    return sum(Z[(a-b)*j%102] for a in angles for b in angles)


def singular(a,b,j):
    return norm2(a,j)==norm2(b,j)


def triangle(angles):
    return any(powers(t,1)==0 for t in combinations(angles,3))


def test(cond,info):
    if not cond:
        raise AssertionError(info)


def flip(w):
    return tuple(sorted(x%102 for x in w))


def mirror_key(sign, coeff):
    a,b,c = coeff
    return (sign, flip((a,b,c)) if sign==1 else (*flip((a,b)), c%102))


def mirror():
    # Theorem 30, section IV. Index 1 or 2 suffices by conjugacy of
    # characters of the same order. In order 51 all exponents are even.
    templates = {}
    for r in R:
        lines = [(51,17+r,-17+r),(17,-17,51+r),(17,-17,r),
                 (17,34,51+r),(17,34,r),(51,17+r,34),(34,r,17-r),
                 (17+r,-17+r,-r)]
        for i,w in enumerate(lines):
            for s in [1,-1]:
                key = mirror_key(1 if i<5 else -1,tuple(s*x for x in w))
                test(templates.setdefault(key,i)==i, ('ambiguous',key))
    used = set()
    for m in (51,102):
        count = Counter()
        for eps in (1,-1):
            ww = range(0,102,102//m)
            seq = (combinations_with_replacement(ww,3) if eps==1 else
                   ((x,y,z) for x,y in combinations_with_replacement(ww,2) for z in ww))
            for x,y,z in seq:
                if gcd(102,x,y,z)!=102//m:
                    continue
                a,b = ((0,x,y,z),(0,)) if eps==1 else ((0,x,y),(0,-z))
                def C(j):
                    return Z[x*j%102]+Z[y*j%102]+eps*Z[z*j%102]
                count['tested']+=1
                if not any(C(j) and not C(17*j) and singular(a,b,j) for j in (1,2)):
                    continue
                count['exceptional']+=1
                if any(singular(a,b,j) and (C(j) or not powers(a,j)) for j in (17,51,85)):
                    count['odd length']+=1
                    continue
                if eps==1 and triangle(a):
                    count['triangle']+=1
                    continue
                key = mirror_key(eps,(x,y,z))
                test(m==102 and key in templates,(m,key))
                used.add(key)
                count[templates[key]]+=1
        print('mirror',m,dict(count))
    test(used==set(templates),('mirror coverage',set(templates)-used))


def rotation_key(a,b):
    # Swap the two partners, conjugate the frame, and rotate the polygon
    # by a 17th root. The latter adds an arbitrary multiple of 6 to
    # every reversed coefficient (multiplication by 2 permutes mod 17).
    return min((flip(tuple(s*(v-u) for v in a)),flip(tuple(s*v+t for v in b)))
               for u,s,t in product(a[:2],(1,-1),range(0,102,6)))


def rotation():
    # Theorem P. Work with the ordered pair of partners first; sorting is
    # for comparison only, and preserves all copies of repeated coefficients.
    templates = {}
    for r in R:
        lines = [((51,r+34),(-17,)),((51,),(-17,17)),
                 ((34,),(-17,-r)),((),(-17,17,r)),
                 ((17,34),(0,)),((17,34),(51,)),
                 ((17,-17),(0,)),((17,-17),(51,))]
        for i,(x,y) in enumerate(lines):
            key = rotation_key((0,r,*x),y)
            test(templates.setdefault(key,i)==i,('ambiguous',key))
    used = set()
    for m in (51,102):
        count = Counter()
        for r,x,y in product(R,range(0,102,102//m),range(0,102,102//m)):
            if gcd(102,r,x,y)!=102//m:
                continue
            for a,b in [((0,r,x,y),(0,)),((0,r,x),(0,y)),((0,r),(0,x,y))]:
                count['tested']+=1
                jj = [i for i in (1,2) if singular(a,b,i)]
                if not jj:
                    continue
                count['primitive R']+=1
                if m==51:
                    test(len(a)==4 and triangle(a),(m,a,b))
                    continue
                test(len(jj)==1,('two orders',a,b))
                j = jj[0]
                test([k for k in range(102) if singular(a,b,k)]==
                     [k for k in range(102) if k%6 in (j,6-j)],(a,b,'modes'))
                # The phase of the reversed placements is not assumed to be
                # in mu_102. Solve for its (17*j)th power. There must be 17*j
                # distinct roots exhibited here, exhausting all complex roots.
                test(powers(b,17*j)!=0,(a,b,j,'rank'))
                shifts=[i for i in range(102)
                        if powers(a,17*j)==powers([v+i for v in b],-17*j)]
                test(len(shifts)==17*j,(a,b,j,shifts))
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

