"""Check the interval and exact-cover proof for a shifted central pentagonal copy.
Only Python's standard library is used. Inputs are JSON, with no executable data.
"""
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import gzip,json,sys

if not __debug__:raise RuntimeError("Assertions must be enabled.")

# a+b*phi with phi=(1+sqrt(5))/2.
def plus(x,y):
    return x[0]+y[0],x[1]+y[1]
def times(x,y):
    a,b=x;c,d=y
    return a*c+b*d,a*d+b*c+b*d
def scale(x,k):
    return x[0]*k,x[1]*k
def sign(x):
    a,b=x
    t=2*a+b
    if t*t>=5*b*b:return (t>0)-(t<0)
    return (b>0)-(b<0)

def number(x):
    (a,b),d=x
    assert all(type(i)==int for i in (a,b,d)) and d>0
    return ((a,b),d)
def cmp(x,y):
    return sign(plus(scale(x[0],y[1]),scale(y[0],-x[1])))
def show(x):
    return '(%d%+d*phi)/%d'%(*x[0],x[1])

# 2Re(r^k) and 2Re(r^k E), E=r^2-r^3.
c=[(2,0),(-1,1),(0,-1),(0,-1),(-1,1)]
g=[plus(c[(k+2)%5],scale(c[(k+3)%5],-1))for k in range(5)]
@lru_cache(None)
def inside(w,q,upper):
    # Is w always in for 0<lambda<q (upper=True), or present at q
    # from the right (upper=False)? In the latter case q=0 is allowed.
    for k in range(5):
        b=(0,0)
        for j,i in enumerate(w):b=plus(b,scale(g[(k-j)%5],i))
        if sign(b)>=0:continue
        a=plus(c[k],(0,1))
        h=sign(plus(scale(a,q[1]),times(b,q[0])))
        if h<0 or (h==0 and not upper):return False
    return True

def step(w,j,d):
    # e_4 = -e_0-e_1-e_2-e_3.
    return tuple(w[i]+d*((j==i)-(j==4))for i in range(4))

def generate(s,L,U,S):
    idx={};sites={};clauses=[];pairs=set()
    def option(w,j,d):
        v=step(w,j,d)
        key=(w,j,d)
        if key not in idx:
            i=idx[key]=len(idx)+1
            for z in [(w,(j+s)%5),(w,(j-s)%5),(v,j)]:
                sites.setdefault(z,[]).append(i)
        return idx[key]
    for w,j in S:
        assert len(w)==4 and all(type(i)==int for i in w)
        assert type(j)==int and 0<=j<5
        w=tuple(w)
        assert inside(w,U,True)
        row=[]
        for d in (-1,1):
            v=step(w,j,d)
            if inside(v,L,False):row.append(option(v,j,-d))
            for k in ((j+s)%5,(j-s)%5):
                if inside(step(w,k,d),L,False):row.append(option(w,k,d))
        clauses.append(row)
    for ids in sites.values():
        for i,j in combinations(ids,2):pairs.add((-i,-j))
    return len(idx),clauses+sorted(pairs)

def contradiction(n,clauses,proof):
    # Check a sequence of reverse unit propagation (RUP) additions.
    # Clause numbers are 1-based. Negative numbers are forbidden as hints.
    if [] in clauses:return
    for target,refs in proof:
        assert all(type(k)==int and 0<abs(k)<=n for k in target)
        false=set(target)
        assert not any(-x in false for x in false)
        conflict=False
        for h in refs:
            assert type(h)==int and 0<h<=len(clauses)
            free=[x for x in clauses[h-1]if x not in false]
            if not free:
                conflict=True
                break
            assert len(free)==1
            false.add(-free[0])
        assert conflict
        clauses.append(target)
    assert clauses[-1]==[]

def check(s):
    src=Path(__file__).with_name(f'ap5-set-{s}.json.gz')
    blocks=json.loads(gzip.decompress(src.read_bytes()))
    reached=((0,0),1);total=0
    for l,u,S,proof in blocks:
        L=number(l);U=number(u)
        assert cmp(L,((0,0),1))>=0 and cmp(L,reached)<=0 and cmp(reached,U)<0
        n,clauses=generate(s,L,U,S)
        contradiction(n,clauses,proof)
        total+=len(proof)
        print('s',s,show(L),'<= lambda <',show(U),'rows',len(S),'additions',len(proof))
        reached=U
    assert cmp(reached,((0,1),1))>=0
    print('Verified',len(blocks),'intervals and',total,'RUP additions.')

if __name__=='__main__':
    for s in map(int,sys.argv[1:] or ['2']):
        assert s in (1,2)
        check(s)
