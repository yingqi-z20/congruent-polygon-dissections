"""正二十边形 28 等分的精确流量核验。坐标和流量均用整系数计算。"""
from bisect import bisect_left,bisect_right
from functools import cache
from pathlib import Path
from collections import defaultdict
import gzip,sys
from field import *

def grid():
    levels=[[] for _ in range(5)]
    rows=(Path(__file__).parent/'levels.txt').read_text().splitlines()
    for row in rows:
        k,p,q,r,s=map(int,row.split())
        assert 0<=k<5
        levels[k].append(mul(SCALE,(p-2*r,q-3*s,r,s)))
    for k,h in enumerate(levels):
        assert all(sign(sub(A,t))>=0 and sign(add(A,t))>=0 for t in h)
        assert all(sign(sub(b,a))>0 for a,b in zip(h,h[1:]))
        assert h==levels[(1-K-k)%5]
        assert h==[mul(-1,t)for t in reversed(levels[k])]
        assert (0,0,0,0) in h
    return levels

# (j,e,b) 表示直线 p+U^(e-2j) bar(p)=b。
def line(j,h):
    return j,1,rot(-j,h+h)

@cache
def meet(l1,l2):
    j,e,b=l1
    k,f,c=l2
    h=e-2*j-f+2*k
    assert h%20!=0
    # (1-U^h)p=b-U^h c，逆元由 20 项等比和给出。
    acc=ZERO
    w=sub(b,rot(h,c))
    for i in range(19,0,-1):
        acc=add(acc,mul(i,w))
        w=rot(h,w)
    assert all(t%20==0 for t in acc)
    p=tuple(t//20 for t in acc)
    assert sub(p,rot(h,p))==sub(b,rot(h,c))
    return p

def cut(poly,j,h):
    edge=line(j,h)
    left,right=[],[]
    prev=sign(sub(h,proj(rot(j,poly[-1][0]))))
    for p,s in poly:
        cur=sign(sub(h,proj(rot(j,p))))
        if prev*cur<0:
            q=meet(s,edge)
            left.append((q,s if prev>0 else edge))
            right.append((q,s if prev<0 else edge))
        if cur>=0:
            left.append((p,edge if cur==0 and prev<0 else s))
        if cur<=0:
            right.append((p,edge if cur==0 and prev>0 else s))
        prev=cur
    assert len(left)>=3 and len(right)>=3
    return left,right


def chambers(S,layer):
    def mid(r):
        assert all(x%2==0 for x in r)
        return tuple(x//2 for x in r+r)
    sector=[(of_real(B),line(0,B)),(of_real(A),(5,0,ZERO)),
            (mid(A),line(0,A)),(mid(B),(5,1,ZERO))]
    polys=[(sector,*([255]*3))]
    for j in range(10):
        heights=S[(layer+j)%5]
        keys=list(map(raw,heights))
        index={h:i for i,h in enumerate(heights)}
        def rank(h):
            if h in index:
                return index[h]
            if sign(sub(h,A))>0:
                return len(heights)
            assert sign(add(h,A))<0
            return -1
        shifts=[proj(rot(j,DIRECTIONS[i])) for i in ids(layer)]
        def masks(r):
            lo=[rank(sub(mul(-1,r),d)) for d in shifts]
            hi=[rank(sub(r,d)) for d in shifts]
            return [sum(1<<i for i in range(8) if lo[i]<b<=hi[i])
                    for b in range(len(heights)+1)]
        mb,ma,md=map(masks,(B,A,D))
        @cache
        def locate(p):
            x=proj(rot(j,p))
            lo=bisect_left(keys,raw(x))
            hi=bisect_right(keys,raw(x))
            assert lo==0 or sign(sub(x,heights[lo-1]))>0
            assert hi==len(heights) or sign(sub(heights[hi],x))>0
            assert lo==hi or sign(sub(x,heights[lo]))==0
            return lo,hi
        nxt=[]
        for poly,b,a,d in polys:
            ranges=[locate(p) for p,_ in poly]
            lower=min(hi for lo,hi in ranges)
            upper=max(lo for lo,hi in ranges)
            for r in range(lower,upper):
                first,poly=cut(poly,j,heights[r])
                nxt.append((first,b&mb[r],a&ma[r],d&md[r]))
            nxt.append((poly,b&mb[upper],a&ma[upper],d&md[upper]))
        polys=nxt
        locate.cache_clear()
    return [(poly,b|(d&~a)) for poly,b,a,d in polys]

def check_cell(poly):
    for i,(p,(j,e,b)) in enumerate(poly):
        prev=poly[i-1][0]
        for x in (prev,p):
            assert add(x,rot(e-2*j,bar(x)))==b
        d=sub(p,prev)
        t=sub(poly[(i+1)%len(poly)][0],p)
        assert sign(sub(times(d[:4],t[4:]),times(d[4:],t[:4])))>0


def pack(p):
    # 每个坐标系数的绝对值严格小于 2^29。两向量相加后，
    # 两个编码相等的和之差的每个系数绝对值均小于 2^31。
    # 取模 2^32 再整除，逐位归纳，故编码对所用端点为单射。
    v=0
    for c in p:
        assert -(1<<29)<c<(1<<29)
        v=(v<<32)+c
    return v

def packed(v,j,e):
    x=rot(j,v)
    return pack(x),pack(rot(e,bar(x)))

SHIFT={(j,e):tuple(packed(v,j,e) for v in DIRECTIONS)
       for j in range(10) for e in (0,1)}

def record(poly,coeff,counts,layer):
    for i,(p,(j,e,_)) in enumerate(poly):
        shifts=SHIFT[j,e]
        a,b=packed(poly[i-1][0],j,e)
        c,d=packed(p,j,e)
        table=counts[e]
        for t,(x,k) in enumerate(zip(coeff,ids(layer))):
            u,v=shifts[k]
            if t<4:
                table[abs(a+u)]+=x
                table[abs(c+u)]-=x
            else:
                table[abs(b+v)]-=x
                table[abs(d+v)]+=x


def verify(slow=False):
    S=grid()
    unit=0
    counts=[defaultdict(int),defaultdict(int)]
    count=0
    with gzip.open(Path(__file__).parent/'weights.txt.gz','rt',encoding='ascii')as weights:
        unit=int(next(weights))
        assert unit>1
        lo=unit
        hi=0
        for layer in range(5):
            polys=chambers(S,layer)
            for poly,mask in polys:
                check_cell(poly)
                coeff=list(map(int,next(weights).split()))
                assert len(coeff)==8 and sum(coeff)==unit
                assert all(0<=w<unit for w in coeff)
                if slow:
                    n=len(poly)
                    center=tuple(map(sum,zip(*(p for p,_ in poly))))
                for k,w in enumerate(coeff):
                    i=ids(layer)[k]
                    assert bool(w)==bool(mask&(1<<k))
                    if slow:
                        z=add(center,mul(n,DIRECTIONS[i]))
                        def inside(s):
                            a=mul(n,s)
                            for j in range(10):
                                v=proj(rot(j,z))
                                if sign(sub(a,v))<=0 or sign(add(a,v))<=0:
                                    return False
                            return True
                        assert bool(w)==(inside(B) or inside(D) and not inside(A))
                    if w:
                        lo=min(lo,w)
                        hi=max(hi,w)
                        count+=1
                record(poly,coeff,counts,layer)
            print('源层',layer,'室数',len(polys),'累计正项',count,flush=True)
            del polys
            meet.cache_clear()
        assert next(weights,None) is None
    assert not any(counts[0].values())
    actual={k:v for k,v in counts[1].items()if v}
    expect={}
    for r,k in ((B,1),(A,-1),(D,1)):
        z=of_real(r)
        expect[abs(pack(z))]=k*unit
        expect[abs(pack(rot(1,z)))]=-k*unit
    assert actual==expect
    print('目标端点核验通过，正项分子范围',lo,hi,'分母',unit)

if __name__=='__main__':
    verify('--slow' in sys.argv[1:])
