"""Verify a nonnegative flow by exact endpoint cancellation in Z[V]."""
from field16 import *
from functools import cmp_to_key, lru_cache
from pathlib import Path
import gzip

BASE = Path(__file__).resolve().parent

# The line of slope s at level h means x*conj(n)+conj(x)*n=h, n=NORMAL[s].
# Put every intersection in the same scaled copy M^{-1} Z[V].
RECIP = {}
M = 2
for i, u in NORMAL.items():
    for j, v in NORMAL.items():
        if i != j:
            p = product(bar(u), v)
            r, d = inverse(sub(p,bar(p)))
            RECIP[i,j] = r, d
            M = lcm(M, d)
for k, (r,d) in RECIP.items():
    RECIP[k] = scale(r, M//d)
UNIT = [scale(v,M) for v in U]


def intersection(a,b):
    i,h = a
    j,k = b
    assert i != j
    p = sub(product(h,NORMAL[j]), product(k,NORMAL[i]))
    return product(p, RECIP[i,j])


def mark(record, key, value):
    new = record.get(key,0)+value
    if new:
        record[key] = new
    else:
        record.pop(key, None)


def oriented(record, s, a, b, weight):
    mark(record, (s,a), weight)
    mark(record, (s,b), -weight)


def target_key(z,m,k):
    # C_16 fixes the positive target layer. Keep both central signs together.
    p=rot(z,-k)
    return (m,min(p,neg(p))),1


def target_edge(record,m,k,p,q,w):
    for z,u in ((p,w),(q,-w)):
        key,eps=target_key(z,m,k)
        if eps:mark(record,key,u*eps)


def region(z):
    """For a point z/(2M) off the boundary, return X, Y, or outside."""
    def inside(b):
        h=scale(b,M)
        return all(sign(sub(rot(z,-j),h))<0 for j in range(16))
    if not inside(L):
        return 'out'
    return 'X' if inside(A) or (inside(C) and not inside(B)) else 'Y'


def edge_data(w,t):
    edges = []
    for a,b,s in boundary(w):
        p,q = sub(a,t),sub(b,t)
        h = dot2(p,NORMAL[s])
        assert h == dot2(q,NORMAL[s])
        x,y = scale(p,M),scale(q,M)
        edges.append((x,y,(s,h),{x,y}))
    return edges


def between(a,b,p):
    return dot_sign(sub(p,a),sub(p,b)) <= 0


def overlap():
    """Endpoint record of X intersect (Y-1), independently of the flow cells."""
    x,y = edge_data('X',ZERO),edge_data('Y',ONE)
    common={}
    for a,b,line,Apts in x:
        for c,d,other,Bpts in y:
            if line[0] == other[0]:
                if line[1] == other[1]:
                    both={p for p in (a,b,c,d) if between(a,b,p) and between(c,d,p)}
                    Apts.update(both)
                    Bpts.update(both)
                    if len(both)>1:
                        assert len(both)==2 and dot_sign(sub(a,b),sub(c,d))<0
                        common.setdefault(line,[]).append(tuple(both))
                continue
            p = intersection(line,other)
            if between(a,b,p) and between(c,d,p):
                Apts.add(p)
                Bpts.add(p)
    rec = {}
    for edges, w, v in ((x,'Y',scale(ONE,2*M)), (y,'X',ZERO)):
        for a,b,(s,h),pts in edges:
            direction = sub(b,a)
            def compare(p,q):
                return dot_sign(sub(p,q),direction)
            pts = sorted(pts,key=cmp_to_key(compare))
            assert pts[0]==a and pts[-1]==b
            for p,q in zip(pts,pts[1:]):
                midpoint2=add(p,q)
                if any(between(scale(l,2),scale(r,2),midpoint2)
                       for l,r in common.get((s,h),[])):
                    continue
                if region(add(midpoint2,v))==w:
                    oriented(rec,s,p,q,-1)
    return rec


def read_lines():
    lines = [None]
    with open(BASE/'lines.txt') as f:
        for row in f:
            m,k,*h = map(int,row.split())
            h = tuple(h)
            assert len(h)==8 and h==bar(h) and (m,k) in NORMAL
            lines.append(((m,k),h))
    return lines



def read_holes():
    out={}
    with open(BASE/'holes.txt') as f:
        scale0=int(next(f))
        assert scale0>0
        for row in f:
            j,e,q,l,r,d,a=map(int,row.split())
            assert j>0 and e in SHIFTS and (j,e) not in out
            assert q in (0,1) and l<r and d<a
            out[j,e]=(q,l,r,d,a)
    return scale0,out


def verify():
    check_parameters()
    lines=read_lines()
    @lru_cache(None)
    def vertex(i,j):
        assert 1<=i<len(lines) and 1<=j<len(lines)
        return intersection(lines[i],lines[j])
    legal=overlap()
    source={}
    for p,q,s in sector():
        oriented(source,s,scale(p,M),scale(q,M),-1)
    target={}
    scale0,H=read_holes()
    counts=[0,0]
    lo,hi,total,n=10**50,0,0,0
    with gzip.open(BASE/'weights.txt.gz','rt') as f:
        D=int(next(f))
        assert D>1
        for p,q,(m,k) in boundary('Y'):
            target_edge(target,m,k,scale(p,M),scale(q,M),-D)
        for row in f:
            n+=1
            fields=list(map(int,row.split()))
            w,ids=fields[:4],fields[4:]
            assert len(ids)>=3 and sum(w)==D and min(w)>=0
            pts=[vertex(min(ids[j-1],i),max(ids[j-1],i)) for j,i in enumerate(ids)]
            for j,i in enumerate(ids):
                p,q=pts[j],pts[(j+1)%len(pts)]
                s=lines[i][0]
                u=sub(q,p)
                assert all(cross_sign(u,sub(x,p))>0 for h,x in enumerate(pts)
                           if h!=j and h!=(j+1)%len(pts))
                oriented(source,s,p,q,1)
            for e,c in zip(SHIFTS,w):
                if not c and (n,e) not in H:
                    continue
                xy=[canonical(p,e) for p in pts]
                yz=[add(p,UNIT[0]) for p in xy]
                eps=-1 if e>=16 else 1
                kind=-1
                if c==0 or c==D:
                    kind,l,r,d,a=H.pop((n,e))
                    assert (c==D)==(kind==1)
                    counts[kind]+=1
                    for p in xy:
                        t=scale(p,scale0)
                        assert sign(sub(t,scale(ONE,l*M)))>=0
                        assert sign(sub(scale(ONE,r*M),t))>=0
                        u=rot(t,-4)
                        assert sign(sub(u,scale(ONE,d*M)))>=0
                        assert sign(sub(scale(ONE,a*M),u))>=0
                else:
                    lo=min(lo,c)
                    hi=max(hi,c)
                    total+=1
                for j,i in enumerate(ids):
                    m,k=lines[i][0]
                    k=((e-k-m) if e>=16 else (k-e))%8
                    h=(j+1)%len(ids)
                    oriented(legal,(m,k),xy[j],xy[h],eps)
                    if c:target_edge(target,m,k,yz[j],yz[h],16*eps*c)
    assert not H,('unused holes',len(H))
    print('zero and unit counts',counts)
    assert not source,('source',len(source))
    assert not target,('target',len(target))
    assert not legal,('support',len(legal))
    print('cells',n,'interior weights',total,'numerators',lo,hi,'denominator',D)
    print('source, target, and support endpoint records OK')


if __name__=='__main__':
    verify()
