"""正十四边形 18 等分的实流核验。Python 标准库，全程整系数算术。"""
from bisect import bisect_left, bisect_right
from functools import cache
from pathlib import Path
from collections import defaultdict
import sys

if not __debug__:
    raise RuntimeError("请去掉 -O，复核需要启用 assert")

# u=2cos(π/7) 满足 u³=u²+2u−1。实数用 1,u,u² 系数表示。
# 复数表示为 a+bU，U=exp(iπ/7)，对应两个实数三元组。
ONE=(1,0,0)
ETA=(2,-1,0)
ZERO=(0,)*6

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def mul(t,x):
    return tuple(t*a for a in x)

def times(x,y):
    a,b,c=x
    d,e,f=y
    v=b*f+c*e
    w=c*f
    return a*d-v-w,a*e+b*d+2*v+w,a*f+b*e+c*d+v+3*w

def of_real(x):
    return x+(0,0,0)

def rot(j,x):
    t=j%14
    a,b,c,d,e,f=x
    if t>=7:
        t-=7
        a,b,c,d,e,f=-a,-b,-c,-d,-e,-f
    for i in range(t):
        a,b,c,d,e,f=-d,-e,-f,a-f,b+d+2*f,c+e+f
    return a,b,c,d,e,f

def bar(x):
    a,b,c,d,e,f=x
    return a-f,b+d+2*f,c+e+f,-d,-e,-f

def proj(x):
    # 2Re(x/(1+U))
    a,b,c,d,e,f=x
    return a+d,b+e,c+f

def norm2(x):
    a,b=x[:3],x[3:]
    return add(add(times(a,a),times(b,b)),times((0,1,0),times(a,b)))

Q=10**15
L=1801937735804838
def cubic(p,q):
    return p**3-p*p*q-2*p*q*q+q**3
assert 3*Q//2<L<2*Q and cubic(L,Q)<0<cubic(L+1,Q)

def raw(x):
    a,b,c=x
    return a*Q*Q+b*L*Q+c*L*L

def sign(x):
    a,b,c=x
    if not (a or b or c):
        return 0
    p,q=L,Q
    while True:
        t=a*q*q+b*p*q+c*p*p
        if abs(t)>(abs(b)+4*abs(c))*q:
            return 1 if t>0 else -1
        p,q=2*p,2*q
        if cubic(p+1,q)<0:
            p+=1

# 统一放大 28 倍。
SCALE=28
R=mul(SCALE,ONE)
V=of_real(R)
DIRECTIONS=tuple(rot(j,V) for j in range(14))*2
BASE=((-1,-8,5),(-4,0,2),(-1,4,-1),(-6,0,3),
      (-9,0,3),(-8,-5,6),(0,-2,2))
A,B,C,D,AA,BB,CC=tuple(times(R,x) for x in BASE)
K=2
def ids(layer):
    return layer,layer+7,14+layer+K,14+(layer+K+7)%14

def equiv(h,r):
    t=times((-1,0,1),sub(h,r))
    return sub(times(h,h),mul(2,times(t,t)))
assert mul(9,sub(add(equiv(A,AA),equiv(C,CC)),equiv(B,BB)))==mul(2,times(D,D))
assert sign(sub(C,CC))>0
assert sign(AA)>0 and sign(sub(BB,A))>0 and sign(sub(CC,B))>0 and sign(sub(D,C))>0
for h,r in ((A,AA),(B,BB),(C,CC)):
    assert sign(sub(h,r))>=0 and sign(sub(mul(2,r),times((0,1,0),h)))>0

def tip(h,r):
    t=times((0,1,1),sub(h,r))
    assert times(t,ETA)==sub(h,r)
    return sub(h,t)+t
def grid():
    levels=[[] for _ in range(7)]
    rows=(Path(__file__).parent/'levels.txt').read_text().splitlines()
    for row in rows:
        k,p,q,r=map(int,row.split())
        assert 0<=k<7
        levels[k].append(mul(SCALE,(p,q,r)))
    for k,h in enumerate(levels):
        assert all(sign(sub(C,t))>=0 and sign(add(C,t))>=0 for t in h)
        assert all(sign(sub(b,a))>0 for a,b in zip(h,h[1:]))
        assert h==levels[(1-K-k)%7]
        assert h==[mul(-1,t)for t in reversed(h)]
        assert (0,0,0) in h
    return levels

# (j,e,b) 表示直线 p+U^(e-2j) bar(p)=b。
def line(j,h):
    return j,1,rot(-j,h+h)

@cache
def meet(l1,l2):
    j,e,b=l1
    k,f,c=l2
    h=e-2*j-f+2*k
    assert h%14!=0
    # (1-U^h)p=b-U^h c，逆元由 14 项等比和给出。
    acc=ZERO
    w=sub(b,rot(h,c))
    for i in range(13,0,-1):
        acc=add(acc,mul(i,w))
        w=rot(h,w)
    assert all(t%14==0 for t in acc)
    p=tuple(t//14 for t in acc)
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
    axis=line(4,(0,0,0))
    def mid(r):
        assert all(x%2==0 for x in r)
        return tuple(x//2 for x in r+r)
    sectors=[[(ZERO,(3,0,ZERO)),(of_real(A),axis),(mid(A),line(0,A))],
             [(of_real(BB),line(0,BB)),(of_real(C),axis),
              (mid(C),line(0,C)),(mid(BB),(3,0,ZERO))]]
    # 前四个五位组为 4 个较大的截距，后三个组为带凹口的较小截距。
    allbits=(1<<20)-1
    polys=[(sector,allbits,0) for sector in sectors]
    for j in range(7):
        heights=S[(layer+j)%7]
        keys=list(map(raw,heights))
        index={h:i for i,h in enumerate(heights)}
        def rank(h):
            if h in index:
                return index[h]
            if sign(sub(h,C))>0:
                return len(heights)
            assert sign(add(h,C))<0
            return -1
        shifts=[proj(rot(j,DIRECTIONS[i])) for i in ids(layer)]+[(0,0,0)]
        def masks(thresholds):
            lo=[rank(sub(mul(-1,r),d)) for r in thresholds for d in shifts]
            hi=[rank(sub(r,d)) for r in thresholds for d in shifts]
            return [sum(1<<i for i in range(len(lo)) if lo[i]<b<=hi[i])
                    for b in range(len(heights)+1)]
        allow=masks((A,B,C,D))
        bad=[((1<<15)-1)^t for t in masks((AA,BB,CC))]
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
        for poly,ok,once in polys:
            ranges=[locate(p) for p,_ in poly]
            lower=min(hi for lo,hi in ranges)
            upper=max(lo for lo,hi in ranges)
            for r in range(lower,upper+1):
                if r<upper:
                    cell,poly=cut(poly,j,heights[r])
                else:
                    cell=poly
                nxt.append((cell,ok&allow[r]&~(once&bad[r]),once|bad[r]))
        polys=nxt
        locate.cache_clear()
    # 每组低四位对应四个邻点，第五位对应起点。
    for poly,ok,_ in polys:
        a,b,c,d=(ok>>(5*i)&31 for i in range(4))
        if (a|(c&~b))&16:
            yield poly,((b&~a)|(d&~c))&15

def check_cell(poly):
    for i,(p,(j,e,b)) in enumerate(poly):
        prev=poly[i-1][0]
        for x in (prev,p):
            assert add(x,rot(e-2*j,bar(x)))==b
        d=sub(p,prev)
        t=sub(poly[(i+1)%len(poly)][0],p)
        assert sign(sub(times(d[:3],t[3:]),times(d[3:],t[:3])))>0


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

SHIFT={(j,e,s):tuple(packed(DIRECTIONS[i],j,e) for i in ids(s))
       for j in range(7) for e in (0,1) for s in range(7)}

def record(poly,coeff,counts,layer):
    for i,(p,(j,e,_)) in enumerate(poly):
        shifts=SHIFT[j,e,layer]
        a,b=packed(poly[i-1][0],j,e)
        c,d=packed(p,j,e)
        table=counts[e]
        for k,(x,(u,v)) in enumerate(zip(coeff,shifts)):
            if not x:
                continue
            if k<2:
                table[abs(a+u)]+=x
                table[abs(c+u)]-=x
            else:
                table[abs(b+v)]-=x
                table[abs(d+v)]+=x

def inside(z,n,h,r):
    limit=mul(n,h)
    low=mul(n,r)
    violations=0
    for j in range(7):
        v=proj(rot(j,z))
        if sign(sub(limit,v))<=0 or sign(add(limit,v))<=0:
            return False
        if sign(sub(low,v))<=0 or sign(add(low,v))<=0:
            violations+=1
    return violations<=1

def verify(slow=False):
    import gzip
    S=grid()
    counts=[defaultdict(int),defaultdict(int)]
    count=0
    with gzip.open(Path(__file__).parent/'weights.txt.gz','rt',encoding='ascii')as weights:
        unit=int(next(weights))
        assert unit>1
        lo=unit
        hi=0
        for layer in range(7):
            size=0
            for poly,mask in chambers(S,layer):
                size+=1
                check_cell(poly)
                coeff=list(map(int,next(weights).split()))
                assert len(coeff)==4 and sum(coeff)==unit
                assert all(0<=w<unit for w in coeff)
                if slow:
                    n=len(poly)
                    center=tuple(map(sum,zip(*(p for p,_ in poly))))
                    assert inside(center,n,A,AA) or (inside(center,n,C,CC) and not inside(center,n,B,BB))
                for k,w in enumerate(coeff):
                    i=ids(layer)[k]
                    assert bool(w)==bool(mask&(1<<k))
                    if slow:
                        z=add(center,mul(n,DIRECTIONS[i]))
                        assert bool(w)==((inside(z,n,B,BB) and not inside(z,n,A,AA))
                                         or (inside(z,n,D,D) and not inside(z,n,C,CC)))
                    if w:
                        lo=min(lo,w)
                        hi=max(hi,w)
                        count+=1
                record(poly,coeff,counts,layer)
            print('源层',layer,'室数',size,'累计正项',count,flush=True)
            meet.cache_clear()
        assert next(weights,None) is None
    assert not any(counts[0].values())
    actual={k:v for k,v in counts[1].items()if v}
    expected=defaultdict(int)
    for h,r,k in ((A,AA,-1),(B,BB,1),(C,CC,-1),(D,D,1)):
        t=tip(h,r)
        z=of_real(r)
        for p,q in ((t,rot(1,bar(t))),(rot(1,z),rot(1,t)),(bar(t),z)):
            expected[abs(pack(p))]+=k*unit
            expected[abs(pack(q))]-=k*unit
    expected={k:v for k,v in expected.items()if v}
    assert actual==expected,(len(actual),len(expected))
    print('目标端点核验通过，正项分子范围',lo,hi,'分母',unit)

if __name__=='__main__':
    verify('--slow' in sys.argv[1:])
