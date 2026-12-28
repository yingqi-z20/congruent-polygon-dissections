"""Independent verification of the n=13 rows of five/cover.tsv.

A point reached from a seed is a sum of at most two constant terms and
2*depth terms linear in the real parameter c. Their angles are exact integer
multiples of pi/78. No Cartesian point is ever rounded. The states of a
whole cycle are enumerated by the equations, without transfer matrices.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial
from pathlib import Path

U = 2**31                 # input scale for c
D = 8_000_000             # seed coefficients
V = 10**20                # cosine table scale
STATES = ((0,0,0),(0,0,1),(0,1,1),(1,0,1),(1,1,1))
ORDER = 156
NORMALS = range(6,156,12)


def require(t, detail):
    if not t:
        raise ValueError(detail)


def table():
    def at(d):
        return sum(Q((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(22))
    pi = 16*at(5)-4*at(239)
    e = 16*Q(1,45*5**45)+4*Q(1,45*239**45)
    require(3 < pi-e < pi+e < Q(22,7), 'pi enclosure')
    first = []
    for i in range(40):
        x = pi*i/78
        y = sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(16))
        err = x**32/factorial(32)+e/2
        a = (V*y+Q(1,2))//1
        require(abs(a-V*y)+V*err<1, ('cosine',i))
        first.append(a)
    result=[]
    for i in range(156):
        j=min(i,156-i)
        result.append(first[j] if j<=39 else -first[78-j])
    return result


COS=table()
PROJ=tuple(tuple(COS[(i-w)%ORDER] for w in NORMALS) for i in range(ORDER))
ZERO=(0,)*13


def hex_cycles(k):
    for row in product(STATES,repeat=6):
        a,b,y=zip(*row)
        for j in range(6):
            if not k:
                p=a[j]+a[j-1]+a[j-2]
                q=b[j]+b[(j+1)%6]+b[(j+2)%6]
            else:
                p=a[j]+a[j-2]+b[(j+1)%6]
                q=b[j]+b[(j+2)%6]+a[j-1]
            if not p==q==y[j]:
                break
        else:
            yield row


def outer_cycles(seq=()):
    if len(seq)==13:
        if seq[-2][0]+seq[-1][2]+seq[0][1]==1 and seq[-1][0]+seq[0][2]+seq[1][1]==1:
            yield seq
        return
    for s in STATES:
        if len(seq)<2 or seq[-2][0]+seq[-1][2]+s[1]==1:
            yield from outer_cycles(seq+(s,))


def index(rows):
    num=len(rows)
    where = []
    for j in range(len(rows[0])):
        by_state=[0]*5
        for r,seq in enumerate(rows):
            by_state[STATES.index(seq[j])] |= 1<<r
        where.append([sum(m for i,m in enumerate(by_state) if bit>>i&1)
                      for bit in range(32)])
    return (1<<num)-1,where


def allowed(active, where):
    return sum(1<<i for i in range(5) if active&where[0][1<<i])


@lru_cache(None)
def constant(seed,i):
    # Exact seeds on rays through an edge point, independent of any C++
    # truncations. Any planar seed is permitted by the pointwise argument.
    if seed==25:
        return (-D*U*COS[6],)*13
    f=(999999,990000,900000,600000,200000)[seed//5]
    h=(0,4,2,1,3)[seed%5]
    return tuple(U*(f*((8-h)*x+h*y)-D*COS[6])
                 for x,y in zip(PROJ[i],PROJ[(i+12)%156]))


@lru_cache(None)
def coefficient(turns):
    if not turns:
        return ZERO
    return tuple(sum((x if k%2==0 else -x) for k,x in enumerate(c))
                 for c in zip(*(PROJ[t] for t in turns)))


class Check:
    def __init__(self):
        out=list(outer_cycles())
        six=[list(hex_cycles(k)) for k in (0,2)]
        require(tuple(map(len,six))==(16,16),'hexagons')
        print('cycles n=13 interior',len(out),'six',*(len(t) for t in six))
        self.out=index(out)
        self.six=[index(t) for t in six]
        self.probes=self.inside=self.outside=0

    def classify(self,i,turns):
        # Each of the thirteen expressions is evaluated at both endpoints.
        # On multiplying by D*U*V, every table entry costs <1 times
        # its coefficient. The seed and apothem cost <= 2*D*U together.
        self.probes+=1
        error=2*D*U+max(abs(self.l),abs(self.r))*len(turns)
        inside=True
        for a,b in zip(constant(self.seed,i),coefficient(turns)):
            x,y=a+self.l*b,a+self.r*b
            if x>error and y>error:
                self.outside+=1
                return 0
            if x>=-error or y>=-error:
                inside=False
        self.inside+=inside
        return 1 if inside else 2

    def hexagon(self,i,turns,depth):
        active,where=self.inner
        for k in (1,2,3,4,5):
            t=k*26
            nxt=tuple((v+t)%156 for v in turns)+(0,t)
            states=self.polygon((i+t)%156,nxt,depth-1)
            active &= where[k][states]
            if not active:
                return 0
        return allowed(active,where)

    def polygon(self,i,turns,depth):
        loc=self.classify(i,turns)
        if loc==0:
            return 1
        if depth==0:
            return 31
        active,where=self.out
        outside=(loc==2)
        for j in range(1,13):
            t=self.step*j
            states=self.hexagon((i+t)%156,tuple((v+t)%156 for v in turns),depth)
            active &= where[j][states]
            outside=outside and bool(states&1)
            if not (outside or active):
                return 0
        return allowed(active,where)|int(outside)

    def test(self,step,k,l,r,depth,seed):
        self.inner=self.six[k//2]
        self.step=step*12
        self.l,self.r=l*D,r*D
        self.seed=seed
        return not (self.polygon(0,(),depth)&self.hexagon(0,(),depth))


def replay():
    rows=[tuple(map(int,line.split())) for line in
          (Path(__file__).resolve().parents[2]/'cover.tsv').read_text().splitlines()]
    rows=[t for t in rows if t[0]==13]
    check=Check()
    n=0
    for step,k in product(range(1,13),(0,2)):
        last=-2*U
        while last<2*U:
            _,s,m,l,r,depth,seed=rows[n]
            require((s,m,l)==(step,k,last) and l<r<=2*U,('coverage',n))
            require(1<=depth<=3 and 0<=seed<=25,('parameters',n))
            require(check.test(step,k,l,r,depth,seed),('residual state',n,rows[n]))
            n+=1
            last=r
    require(n==len(rows)==1458,n)
    print('rotation groups=24 intervals=',n,'observations=',check.probes,
          'inside=',check.inside,'outside=',check.outside,'residual=0')


if __name__=='__main__':
    replay()
