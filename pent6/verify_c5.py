"""A common center for three direct pentagon rotations and a mirror triple.
Exact interval proof. Python 3.9+, standard library only.
"""
from collections import deque
from functools import cmp_to_key,lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# a + b phi, phi^2=phi+1
def add(x,y):return x[0]+y[0],x[1]+y[1]
def opposite(x):return -x[0],-x[1]
def times(x,c):return x[0]*c,x[1]*c
def mul(x,y):
    a,b=x
    c,d=y
    return a*c+b*d,a*d+b*c+b*d
def sign(x):
    a,b=x
    u=2*a+b
    if not b:return (u>0)-(u<0)
    if u*u>5*b*b:return 1 if u>0 else -1
    return 1 if b>0 else -1

# Positive quotients of elements of Z[phi]
def cmp(x,y):return sign(add(mul(x[0],y[1]),opposite(mul(x[1],y[0]))))
ZERO=((0,0),(1,0))
ONE=((1,0),(1,0))

# Elements of Z[r], represented by a 5-tuple with last entry zero.
def shift(z,j,d):
    v=list(z)
    v[j%5]+=d
    return tuple(x-v[-1] for x in v)
CO=((2,0),(-1,1),(0,-1),(0,-1),(-1,1))
@lru_cache(None)
def extent(z):
    # x = 1 - eps. For positive eps small enough, x + s*z is
    # in the pentagon exactly if 0<s<extent(z), within 0<s<1.
    bound=ONE
    for i in range(5):
        t=(0,0)
        for j,y in enumerate(z):
            t=add(t,times(CO[(i+j)%5],y))
        if sign(t)>=0:continue
        q=add(CO[i],(0,1)),opposite(t)
        if cmp(q,bound)<0:bound=q
    return bound


def graph(depth):
    # A star (sig,z) has its j-th site represented by
    # x + s*(z+r^(sig-j)), which is to be rotated through r^j.
    roots=[(1,(0,-1,0,0,0))]
    ids={roots[0]:0}
    levels=[0]
    sites=[]
    adj=[]
    for i,(sig,z) in enumerate(roots):
        row=[]
        links=[]
        for j in range(5):
            pt=shift(z,sig-j,1)
            t=extent(pt)
            row.append(t)
            other=(-sig,shift(pt,-sig-j,-1))
            if levels[i]<depth and cmp(t,ZERO)>0 and other not in ids:
                ids[other]=len(roots)
                roots.append(other)
                levels.append(levels[i]+1)
            links.append(other)
        sites.append(row)
        adj.append(links)
    links=[[ids.get(other,-1) for other in row] for row in adj]
    bounds=sorted({ZERO,ONE}.union(*(set(row) for row in sites)),key=cmp_to_key(cmp))
    numbers={}
    idx=-1
    previous=None
    for b in bounds:
        if previous is None or cmp(previous,b):
            idx+=1
            previous=b
        numbers[b]=idx
    assert numbers[ZERO]==0 and numbers[ONE]==idx
    cut=[[numbers[b] for b in row] for row in sites]
    for i,row in enumerate(links):
        for j,h in enumerate(row):
            if h>=0:
                assert links[h][j]==i and cut[h][j]==cut[i][j]
    return cut,links,idx


STATES=(0,0b00111,0b01110,0b11100,0b11001,0b10011)

@lru_cache(None)
def forced(yes,no):
    all_yes=all_no=31
    for s in STATES:
        if s&yes==yes and not (s&no):
            all_yes&=s
            all_no&=31^s
    return all_yes,all_no


def impossible(cut,links,lo,hi):
    # [lo,hi) in the ordered list of critical values.
    # A required link has threshold at least hi. A forbidden slot has
    # threshold at most lo. For intermediate thresholds we drop the link.
    n=len(cut)
    yes=[0]*n
    no=[sum(1<<j for j,t in enumerate(row) if t<=lo) for row in cut]
    pending=deque(range(n))
    while pending:
        i=pending.popleft()
        on,off=forced(yes[i],no[i])
        if on&off:return True
        yes[i]=on
        no[i]=off
        for j,h in enumerate(links[i]):
            if h<0 or cut[i][j]<hi:continue
            bit=1<<j
            if on&bit and not no[h]&bit:
                no[h]|=bit
                pending.append(h)
            if off&bit and not yes[h]&bit:
                yes[h]|=bit
                pending.append(h)
    return False


def check(depth=10):
    cut,links,idx=graph(depth)
    print("depth",depth,"stars",len(cut),"elementary intervals",idx)
    def walk(i,j):
        if impossible(cut,links,i,j):return 1
        if j-i<=1:raise ValueError((i,j))
        k=(i+j)//2
        return walk(i,k)+walk(k,j)
    print("Verified",walk(0,idx),"intervals.")


if __name__=='__main__':check()
