"""Recheck Theorems 33(3) and 36 by eliminating g before planar clipping.

Only exact integer arithmetic. No import of verify_gap or verify_direct11.
Angles x,y and t=g/2 are in turns. A polygon is a cyclic list of vertices
(X,Y,Z) with x=X/Z, y=Y/Z, Z>0, allowing singletons and segments.
"""
from collections import Counter
from functools import lru_cache
from math import gcd
import argparse

S=13000  # common denominator for all intervals in the six searches
START=((0,0,1),(1,2,3),(0,1,2))
OPEN=((1,0,0),(-2,1,0),(1,-2,1))
CASES=((0,0,11),(1,0,12),(1,33,13),(1,36,14),(-1,33,12),(-1,36,14))


def form(f,p):
    a,b,c=f
    x,y,z=p
    return a*x+b*y+c*z


def minus(u,v):
    return u[0]-v[0],u[1]-v[1],u[2]-v[2]


def cross(p,q):
    x,y,z=p
    u,v,w=q
    return y*w-z*v,z*u-x*w,x*v-y*u


def primitive(x,y,z):
    g=gcd(x,y,z)
    return x//g,y//g,z//g


@lru_cache(150000)
def cut(points,line):
    """Walk the projected boundary, inserting only strict crossings."""
    if not points:
        return ()
    out=[]
    p=points[-1]
    a=form(line,p)
    for q in points:
        b=form(line,q)
        if a*b<0:
            # The homogeneous form vanishes at |b|p+|a|q.
            u,v=abs(b),abs(a)
            out.append(primitive(u*p[0]+v*q[0],u*p[1]+v*q[1],u*p[2]+v*q[2]))
        if b>=0:
            out.append(q)
        p,a=q,b
    return tuple(dict.fromkeys(out))


@lru_cache(80000)
def dimension(points,extra):
    """-1 means empty or impossible by the preceding discrete lemmas."""
    if not points or any(max(form(q,p) for p in points)<=0 for q in OPEN):
        return -1
    if len(points)==1:
        a,b,h=points[0]
        if h%3 or {a%3,b%3}!={1,2} or h<=42 or h==48:
            return -1
        if any((3*k)%h==0 for k in (a,b,b-a)):
            return -1
        return 0
    line=primitive(*cross(points[0],points[1]))
    if any(form(line,p) for p in points[2:]):
        return 2
    a,b,c=line
    if extra and any(all(3*(u*x+v*y)==k*z for x,y,z in points)
                     for u,v in ((1,0),(0,1),(-1,1)) for k in (1,2)):
        return -1
    if (a-b)%3:
        return -1
    # If (a,b)=d*(1,1), d*(1,-2), d*(-2,1) up to sign, then the order
    # of the sum after changing the origin is d, by primitivity.
    d=gcd(a,b)
    if d in (2,3) and (a==b or a+2*b==0 or b+2*a==0):
        return -1
    return 1


def intervals(e,g):
    # Values of the occupied angle modulo one. Zero is always included.
    if e==0:
        return ((S//4,S),)  # open left endpoint is checked in occupation()
    if not g:
        return ((0,0),(30*(S//130),127*(S//130)))
    lo,hi=(S//13,S-S//13) if e>0 else (2*S//13,S)
    if g!=33:
        return ((0,0),(lo,hi))
    pieces=([(0,1),(76,83),(148,172),(213,787),(828,852),(917,924),(999,1000)] if e>0
            else [(0,1),(76,80),(153,163),(224,253),(288,791),(826,855),(916,926),(999,1000)])
    overlap=((max(lo,a*S//1000),min(hi,b*S//1000)) for a,b in pieces)
    return ((0,0),)+tuple((a,b) for a,b in overlap if a<=b)


def occupation(poly,ij,ranges,strict,reference):
    i,j=ij
    cell=[(i*x+j*y)//z for x,y,z in poly]
    a,b=i*S,j*S
    for k in range(min(cell)-int(strict or not reference),max(cell)+1):
        for lo,hi in ranges:
            left=a,b,-S*k-lo
            right=-a,-b,S*k+hi
            v=cut(cut(poly,left),right)
            if v and (not strict or any(form(left,p)>0 for p in v)):
                yield v


def sector(P,L,H,col,e,g):
    """Maintain all affine lower and upper bounds on the same S*t."""
    if not g:
        yield P,L,H
        return
    i,j,s=col
    i*=s
    j*=s
    lo,hi=(7*S//100,9*S//100) if e<0 and s<0 else (0,0)
    margin=S*g//200
    # k=floor(s*(i0*x+j0*y)-t+T') and 0<=t<=1, 0<=T'<=.09.
    span=[(i*x+j*y)//z for x,y,z in P]
    for k in range(min(span)-1,max(span)+2):
        l=S*i,S*j,lo+margin-S*(k+1)
        u=S*i,S*j,hi-margin-S*k
        V=P
        for e0 in H:
            V=cut(V,minus(e0,l))
            if not V:
                break
        if not V:
            continue
        for e0 in L:
            V=cut(V,minus(u,e0))
            if not V:
                break
        if V:
            yield V,L+(l,),H+(u,)


def weight(row):
    i,j=row[:2]
    return (abs(i)+abs(j)+abs(i+j))//2


def blocks(row,used):
    x,y,s=row
    for i,j in ((x,y),(x,y-s),(x-s,y)):
        block=((i,j,s),(i,j+s,s),(i+s,j,s))
        if used.isdisjoint(block):
            yield block


def run(e,g,r,reference=False,observe=None):
    counts=Counter()
    choices=intervals(e,g)

    def search(P,L,H,used,need):
        d=dimension(P,bool(e))
        if d<0:
            return
        counts[d]+=1
        if observe:
            observe(used,need,P,L,H)
        if not need:
            raise ArithmeticError(('surviving assignment',e,g,P,used))
        # Choose any unmet row. Only the ordering of full branches depends on it.
        if reference:
            # The original traversal stops grading rows at the FIRST singleton,
            # even if another row has zero options.
            options=None
            for row in sorted(need,key=lambda v:(weight(v),v)):
                moves=tuple(blocks(row,used))
                if options is None or len(moves)<len(options):
                    options=moves
                    if len(options)<=1:
                        break
        else:
            options=min(((tuple(blocks(row,used)),row) for row in need),
                        key=lambda t:(len(t[0]),weight(t[1]),t[1][1],t[1][0],-t[1][2]))[0]
        for col in options:
            occ=used.union(col)
            due=need.difference(col)
            V=[P]
            for i,j,s in col:
                partner=(i,j,-s)
                if partner in occ:
                    continue
                if weight(partner)<=r:
                    due.add(partner)
                # The origin satisfies all root conditions automatically.
                if i or j:
                    V=[nextpoly for poly in V
                       for nextpoly in occupation(poly,(i,j),choices,e==0,reference)]
                if not V:
                    break
            for poly in V:
                for q,low,high in sector(poly,L,H,col[0],e,g):
                    search(q,low,high,occ,due)
    search(START,((0,0,0),),((0,0,S),),set(),{(0,0,1),(0,0,-1)})
    print('center',e,'gap',g,'radius',r,'points',counts[0],'lines',counts[1],
          'polygons',counts[2],'residual',0,flush=True)
    cut.cache_clear()
    dimension.cache_clear()


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--case',type=int,choices=range(6))
    p.add_argument('--reference-order',action='store_true')
    a=p.parse_args()
    for idx,params in enumerate(CASES):
        if a.case is None or a.case==idx:
            run(*params,reference=a.reference_order)

