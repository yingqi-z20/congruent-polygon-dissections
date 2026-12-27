"""正十八边形 21 等分的实流核验。Python 标准库，全程整系数算术。"""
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
DIRECTIONS=tuple(rot(j,v) for v in (V,bar(V)) for j in range(18))

def grid():
    shifts={proj(z) for z in DIRECTIONS}
    assert len(shifts)==10
    s0={mul(k,R) for k in (-7,-5,-2,2,5,7)}
    s1=s0|{(0,0,0)}|{add(a,b) for a in s0 for b in shifts}
    s2=s1|{add(a,add(b,c)) for a in s0 for b in shifts for c in shifts}
    s3=s2|{add(a,b) for a in s2 for b in shifts}
    limit=mul(5,R)
    s=sorted((x for x in s3 if sign(sub(limit,x))>=0 and sign(add(limit,x))>=0),key=raw)
    assert len(s)==345 and all(sign(sub(b,a))>0 for a,b in zip(s,s[1:]))
    return s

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
    r=of_real(R)
    m=mul(SCALE//2,F+F)
    sector=[(mul(2,r),line(0,mul(2,R))),
            (mul(5,r),line(5,(0,0,0))),
            (mul(5,m),line(0,mul(5,R))),
            (mul(2,m),(4,0,ZERO))]
    heights=grid()
    keys=list(map(raw,heights))
    index={h:i for i,h in enumerate(heights)}
    limit=mul(5,R)
    def rank(h):
        if h in index:
            return index[h]
        if sign(sub(h,limit))>0:
            return len(heights)
        assert sign(add(h,limit))<0
        return -1
    polys=[(sector,*([(1<<36)-1]*3))]
    for j in range(9):
        shifts=[proj(rot(j,v)) for v in DIRECTIONS]
        def masks(r):
            lo=[rank(sub(mul(-r,R),d)) for d in shifts]
            hi=[rank(sub(mul(r,R),d)) for d in shifts]
            return [sum(1<<i for i in range(36) if lo[i]<b<=hi[i])
                    for b in range(len(heights)+1)]
        m2,m5,m7=map(masks,(2,5,7))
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
        for poly,a,b,c in polys:
            ranges=[locate(p) for p,_ in poly]
            lower=min(hi for lo,hi in ranges)
            upper=max(lo for lo,hi in ranges)
            for r in range(lower,upper):
                first,poly=cut(poly,j,heights[r])
                nxt.append((first,a&m2[r],b&m5[r],c&m7[r]))
            nxt.append((poly,a&m2[upper],b&m5[upper],c&m7[upper]))
        polys=nxt
        locate.cache_clear()
    return [(poly,a|(c&~b)) for poly,a,b,c in polys]

def check_cell(poly):
    for i,(p,(j,e,b)) in enumerate(poly):
        prev=poly[i-1][0]
        for x in (prev,p):
            assert add(x,rot(e-2*j,bar(x)))==b
        d=sub(p,prev)
        t=sub(poly[(i+1)%len(poly)][0],p)
        assert sign(sub(times(d[:3],t[3:]),times(d[3:],t[:3])))>0

def canonical(x):
    a,b,c,d,e,f=x
    return min(x,(-a,-b,-c,-d,-e,-f))

def verify(slow=False):
    polys=chambers()
    assert len(polys)==44632
    weights=(Path(__file__).parent/'weights.txt').read_text().splitlines()
    assert len(weights)==len(polys)
    unit=3145728
    count=0
    endpoints=defaultdict(int)
    def record(j,e,p,k,w):
        x=rot(j,p)
        b=(k+j)%3
        endpoints[e,b,canonical(x)]+=w
        endpoints[e,(e-b)%3,canonical(rot(e,bar(x)))]-=w
    for idx,((poly,mask),row) in enumerate(zip(polys,weights)):
        check_cell(poly)
        coeff=list(map(int,row.split()))
        assert len(coeff)==36 and all(w==0 or 45160<=w<=3099988 for w in coeff)
        assert all(sum(coeff[18*k+i:18*(k+1):2])==unit for k in (0,1) for i in (0,1))
        if slow:
            n=len(poly)
            center=tuple(map(sum,zip(*(p for p,_ in poly))))
        for k,(d,w) in enumerate(zip(DIRECTIONS,coeff)):
            legal=bool(mask&(1<<k))
            if slow:
                z=add(center,mul(n,d))
                def inside(s):
                    a=mul(n*s,R)
                    for j in range(9):
                        v=proj(rot(j,z))
                        if sign(sub(a,v))<=0 or sign(add(a,v))<=0:
                            return False
                    return True
                assert legal==(inside(2) or (inside(7) and not inside(5)))
            assert bool(w)==legal,(idx,k)
            if not w:
                continue
            count+=1
            for i,(p,(j,e,_)) in enumerate(poly):
                record(j,e,add(poly[i-1][0],d),k,w)
                record(j,e,add(p,d),k,-w)
    assert count==672164
    result={k:w for k,w in endpoints.items() if w}
    expected={}
    for b in range(3):
        for s,sig in [(2,1),(5,-1),(7,1)]:
            z=mul(s,of_real(R))
            expected[1,b,canonical(z)]=sig*unit
            expected[1,b,canonical(rot(1,z))]=-sig*unit
    assert result==expected,(len(result),list(result.items())[:10])
    print('严格实流已核验',len(polys),'个源胞腔',count,'个正系数')
    print('目标边界剩余端点（合并相差半转的两项）',len(result),'个')

if __name__=='__main__':
    verify('--slow' in sys.argv[1:])
