"""正十八边形 15 等分的实流核验。Python 标准库，全程整系数算术。"""
from bisect import bisect_left, bisect_right
from functools import cache
from pathlib import Path
from collections import defaultdict
import sys

if not __debug__:
    raise RuntimeError("请去掉 -O，复核需要启用 assert")

# u=2cos(π/9) 满足 u³=3u+1。实数用 1,u,u² 系数表示。
# 复数表示为 a+bU，U=exp(iπ/9)，对应两个实数三元组。
ONE=(1,0,0)
F=(4,0,-1)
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
    return a*d+v,a*e+b*d+3*v+w,a*f+b*e+c*d+3*w

def of_real(x):
    return x+(0,0,0)

def rot(j,x):
    t=j%18
    a,b,c,d,e,f=x
    if t>=9:
        t-=9
        a,b,c,d,e,f=-a,-b,-c,-d,-e,-f
    for i in range(t):
        a,b,c,d,e,f=-d,-e,-f,a+f,b+d+3*f,c+e
    return a,b,c,d,e,f

def bar(x):
    a,b,c,d,e,f=x
    return a+f,b+d+3*f,c+e,-d,-e,-f

def proj(x):
    # 2Re(x/(1+U))
    a,b,c,d,e,f=x
    return a+d,b+e,c+f

def norm2(x):
    a,b=x[:3],x[3:]
    return add(add(times(a,a),times(b,b)),times((0,1,0),times(a,b)))

Q=10**15
L=1879385241571816
def cubic(p,q):
    return p**3-3*p*q**2-q**3
assert Q<L<2*Q and cubic(L,Q)<0<cubic(L+1,Q)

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

# 统一放大 36 倍。
SCALE=36
R=mul(SCALE,F)
V=mul(SCALE,ONE+ONE)
DIRECTIONS=tuple(rot(j,V) for j in range(18))
BASE=((8,7,-5),(-2,9,-2),(0,8,-1),(5,5,0))
A,B,C,D=tuple(times(R,x) for x in BASE)
Y1=times(A,A)
Y2=times(B,B)
Y3=times(C,C)
Y4=times(D,D)
assert mul(5,sub(add(Y1,Y3),Y2))==mul(2,Y4)
assert sign(A)>0 and sign(sub(B,A))>0 and sign(sub(C,B))>0 and sign(sub(D,C))>0

def grid():
    path=Path(__file__).parent/'levels.txt'
    H=[tuple(int(k)*SCALE for k in l.split()) for l in path.read_text().splitlines()]
    assert len(H)==821
    assert all(len(h)==3 and sign(sub(C,h))>=0 and sign(add(C,h))>=0 for h in H)
    assert all(sign(sub(b,a))>0 for a,b in zip(H,H[1:]))
    assert (0,0,0) in H and set(H)=={mul(-1,h) for h in H}
    return H

# (j,e,b) 表示直线 p+U^(e-2j) bar(p)=b。
def line(j,h):
    return j,1,rot(-j,h+h)

@cache
def meet(l1,l2):
    j,e,b=l1
    k,f,c=l2
    h=e-2*j-f+2*k
    assert h%18!=0
    # (1-U^h)p=b-U^h c，逆元由 18 项等比和给出。
    acc=ZERO
    w=sub(b,rot(h,c))
    for i in range(17,0,-1):
        acc=add(acc,mul(i,w))
        w=rot(h,w)
    assert all(t%18==0 for t in acc)
    p=tuple(t//18 for t in acc)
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


def chambers():
    axis=line(5,(0,0,0))
    def mid(x):
        assert all(t%2==0 for t in x)
        return tuple(t//2 for t in x+x)
    sectors=[[(ZERO,(4,0,ZERO)),(of_real(A),axis),(mid(A),line(0,A))],
             [(of_real(B),line(0,B)),(of_real(C),axis),
              (mid(C),line(0,C)),(mid(B),(4,0,ZERO))]]
    heights=grid()
    keys=list(map(raw,heights))
    index={h:i for i,h in enumerate(heights)}
    limit=C
    def rank(h):
        if h in index:
            return index[h]
        if sign(sub(h,limit))>0:
            return len(heights)
        assert sign(add(h,limit))<0
        return -1
    polys=[(sector,*([(1<<18)-1]*4)) for sector in sectors]
    for j in range(9):
        shifts=[proj(rot(j,v)) for v in DIRECTIONS]
        def masks(r):
            lo=[rank(sub(mul(-1,r),d)) for d in shifts]
            hi=[rank(sub(r,d)) for d in shifts]
            return [sum(1<<i for i in range(18) if lo[i]<b<=hi[i])
                    for b in range(len(heights)+1)]
        ma,mb,mc,md=map(masks,(A,B,C,D))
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
        for poly,a,b,c,d in polys:
            ranges=[locate(p) for p,_ in poly]
            lower=min(hi for lo,hi in ranges)
            upper=max(lo for lo,hi in ranges)
            for r in range(lower,upper):
                first,poly=cut(poly,j,heights[r])
                nxt.append((first,a&ma[r],b&mb[r],c&mc[r],d&md[r]))
            nxt.append((poly,a&ma[upper],b&mb[upper],c&mc[upper],d&md[upper]))
        polys=nxt
        locate.cache_clear()
    return [(poly,(b&~a)|(d&~c)) for poly,a,b,c,d in polys]

def check_cell(poly):
    for i,(p,(j,e,b)) in enumerate(poly):
        prev=poly[i-1][0]
        for x in (prev,p):
            assert add(x,rot(e-2*j,bar(x)))==b
        d=sub(p,prev)
        t=sub(poly[(i+1)%len(poly)][0],p)
        assert sign(sub(times(d[:3],t[3:]),times(d[3:],t[:3])))>0


def verify(slow=False):
    import gzip
    polys=chambers()
    assert len(polys)==205040
    path=Path(__file__).parent/'weights.txt.gz'
    weights=gzip.open(path,'rt',encoding='ascii')
    unit=int(next(weights))
    assert unit>1
    count=0
    endpoints=defaultdict(int)
    lo=unit
    hi=0
    def record(j,e,p,k,w):
        x=rot(j,p)
        b=(k+j)%2
        if b:
            x=mul(-1,x)
        y=rot(e,bar(x))
        if e==0:
            y=mul(-1,y)
        endpoints[e,x]+=w
        endpoints[e,y]-=w
    for idx,(poly,mask) in enumerate(polys):
        check_cell(poly)
        coeff=list(map(int,next(weights).split()))
        assert len(coeff)==18 and all(0<=w<unit for w in coeff)
        assert all(sum(coeff[i::3])==unit for i in (0,1,2))
        if slow:
            n=len(poly)
            center=tuple(map(sum,zip(*(p for p,_ in poly))))
        for k,(d,w) in enumerate(zip(DIRECTIONS,coeff)):
            legal=bool(mask&(1<<k))
            if slow:
                z=add(center,mul(n,d))
                def inside(s):
                    a=mul(n,s)
                    for j in range(9):
                        v=proj(rot(j,z))
                        if sign(sub(a,v))<=0 or sign(add(a,v))<=0:
                            return False
                    return True
                assert legal==((inside(B) and not inside(A)) or (inside(D) and not inside(C)))
            assert bool(w)==legal,(idx,k)
            if not w:
                continue
            lo=min(lo,w);hi=max(hi,w)
            count+=1
            for i,(p,(j,e,_)) in enumerate(poly):
                record(j,e,add(poly[i-1][0],d),k,w)
                record(j,e,add(p,d),k,-w)
    assert next(weights,None) is None
    weights.close()
    assert count==2331346
    result={k:w for k,w in endpoints.items() if w}
    expected={}
    for s,sig in ((A,-1),(B,1),(C,-1),(D,1)):
        for k in (-1,1):
            z=mul(k,of_real(s))
            expected[1,z]=sig*unit
            expected[1,rot(1,z)]=-sig*unit
    assert result==expected,(len(result),list(result.items())[:10])
    print('严格实流已核验',len(polys),'个源胞腔',count,'个正系数')
    print('正分子范围',lo,hi,'共同分母',unit)
    print('目标边界剩余端点（零层、两种标准平行类）',len(result),'个')

if __name__=='__main__':
    verify('--slow' in sys.argv[1:])
