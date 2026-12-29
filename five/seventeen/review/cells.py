"""Exact relative-interior inclusion for every saved direct and mixed row.

This tests surviving regions. It does not prove that a deleted region was empty.
"""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path

RECORDS = Path(__file__).resolve().parents[3]/'复核记录/十七边形'
F = 2**20


def check(test,*detail):
    if not test:
        raise ValueError(*detail)


def cross(a,b,c):
    x,y,z = a
    p,q,r = b
    i,j,k = c
    return (y*r-z*q)*i+(z*p-x*r)*j+(x*q-y*p)*k


def side(t):
    return (t>0)-(t<0)


def edges(v):
    return zip(v,v[1:]+v[:1])


def same(a,b):
    x,y,z = a
    p,q,r = b
    return x*r==p*z and y*r==q*z


def inside(child,parent):
    if len(parent)==1:
        return len(child)==1 and same(child[0],parent[0])
    if len(parent)==2:
        if any(cross(*parent,p) for p in child):
            return False
        for a,b in edges(parent):
            k = int(a[0]*b[2]==a[2]*b[0])
            sign = side(b[k]*a[2]-a[k]*b[2])
            ds = [sign*(p[k]*a[2]-p[2]*a[k]) for p in child]
            if min(ds)<0 or max(ds)==0:
                return False
        return True
    for a,b in edges(parent):
        ds = [cross(a,b,p) for p in child]
        # Parent vertices have been put in counterclockwise order.
        if min(ds)<0 or max(ds)==0:
            return False
    return True


class Cell:
    def __init__(self,line):
        self.line = line
        first,second = line.split(' T ')
        *key,_,dim,g = first.split()[:6]
        self.key = tuple(map(int,key))
        self.dim = int(dim)
        self.g = int(g)
        check((self.key[0]+1)*F<=self.g<=17*F,line)
        xyz = list(map(int,first.split()[6:]))
        v = list(zip(xyz[::3],xyz[1::3],xyz[2::3]))
        check(len(xyz)==3*len(v) and self.dim==min(len(v)-1,2)
              and all(p[2]>0 for p in v),line)
        check(not any(same(p,q) for i,p in enumerate(v) for q in v[:i]),line)
        if self.dim==2:
            s = {side(cross(a,b,c)) for a,b in edges(v) for c in v}
            check(s in ({0,1},{0,-1}),line)
            if -1 in s:
                v.reverse()
        self.v = v
        t = list(map(int,second.split()))
        check(t and len(t)%2==0 and 0<=t[0] and t[-1]<=17*F
              and all(a<b for a,b in zip(t,t[1:])),line)
        self.t = list(zip(t[::2],t[1::2]))

    def contains(self,c):
        return (self.g>=c.g and self.dim>=c.dim and inside(c.v,self.v) and
                all(any(l<=a and b<=r for l,r in self.t) for a,b in c.t))

    def buckets(self,scale):
        def span(i):
            a = [p[i]*scale//p[2] for p in self.v]
            return range(min(a),max(a)+1)
        return product(span(0),span(1))


def transitions(direct,grid=False):
    branch = 'direct' if direct else 'mixed'
    domain = [(0,17,2),(17,17,3),(0,17,1)] if direct else [(0,0,1),(17,17,2),(0,17,1)]
    parents = []
    for level in range(5 if direct else 10 if grid else 8):
        path = RECORDS/('grid' if level>7 else branch)/f'stage{level}.txt'
        lines = path.read_text().splitlines()
        check(len(set(lines))==len(lines),path,'duplicate row')
        children = [Cell(s) for s in lines]
        bins = defaultdict(list)
        scale = 4 if level<=1 else 2**(level+2)
        for p in parents:
            for box in p.buckets(scale):
                bins[p.key,box].append(p)
        kept = defaultdict(list)
        for c in children:
            j,d,k = c.key
            check(k==-1 if level<2 else k>=0,c.line)
            if not level:
                check(inside(c.v,domain),c.line)
                p = None
            else:
                key = j,d,-1 if level==2 else k
                x,y,z = map(sum,zip(*c.v))
                matches = [p for p in bins[key,(x*scale//z,y*scale//z)] if p.contains(c)]
                check(len(matches)==1,level,c.line,[v.line for v in matches])
                p, = matches
            kept[c.key,p].append(c.line.split(' ',3)[-1])
        yield level,parents,children,kept
        parents = children


if __name__=='__main__':
    for direct in (True,False):
        print('direct' if direct else 'mixed + control grid')
        print('level rows points segments polygons direction_intervals')
        for level,parents,children,kept in transitions(direct,not direct):
            dims=Counter(c.dim for c in children)
            print(level,len(children),*(dims[i] for i in range(3)),sum(len(c.t) for c in children),flush=True)
        print('checked all retained cells')
