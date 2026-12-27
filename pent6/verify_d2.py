"""Independent verifier for d2_cert.json. Python 3.9+, standard library only.
All sign decisions are made in Z[phi]. No sampling or numerical tolerances.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
from collections import Counter
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Pairs (a,b) denote a+b*phi, phi=(1+sqrt(5))/2.
O=(0,0)
I=(1,0)
F=(0,1)
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[0],-x[1])
def mul(x,y):
    a,b=x;c,d=y
    return a*c+b*d,a*d+b*c+b*d
def sgn(x):
    a,b=x
    k=2*a+b
    if b==0:return (k>0)-(k<0)
    if k*k<5*b*b:return 1 if b>0 else -1
    return 1 if k>0 else -1

def dot(x,y):
    v=O
    for a,b in zip(x,y):v=add(v,mul(a,b))
    return v

def det(a,b,c):
    ans=O
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        minor=add(mul(b[j],c[k]),neg(mul(c[j],b[k])))
        ans=add(ans,mul(a[i],minor))
    return ans

# Three planes in (d,p,q) have a unique intersection iff the last
# cofactor is nonzero. Store it in homogeneous coordinates with W>0.
@lru_cache(None)
def intersect(A,B,C):
    mat=A,B,C
    h=det(A[:3],B[:3],C[:3])
    if h==O:return None
    v=[]
    for j in range(3):
        w=det(*(row[:j]+row[j+1:] for row in mat))
        v.append(w if j==1 else neg(w))
    v.append(h)
    if sgn(h)<0:v=[neg(x) for x in v]
    return tuple(v)

# Each constraint (row,closed) is row*(d,p,q,1) >= 0 or > 0.
# Reconstruct vertices from all triples, including lower-dimensional cells.
def polytope(conditions):
    rows=[a for a,_ in conditions]
    points=set()
    for triple in combinations(rows,3):
        x=intersect(*triple)
        if x is None or x in points:continue
        if all(sgn(dot(a,x))>=0 for a in rows):points.add(x)
    strict=[a for a,closed in conditions if not closed]
    assert points
    assert all(any(sgn(dot(a,x))>0 for x in points)for a in strict)
    def entails(a,closed):
        face=[]
        for x in points:
            test=sgn(dot(a,x))
            if test<0:return False
            if not test:face.append(x)
        if closed or not face:return True
        return any(all(dot(row,x)==O for x in face) for row in strict)
    return entails

# Projection arrays indexed by the five directions r^i.
# co[i]=2 Re(r^i), sn[i]=Im(r^i)/sin(72 degrees).
co=((2,0),(-1,1),(0,-1),(0,-1),(-1,1))
sn=(O,I,(-1,1),(1,-1),(-1,0))
def five(a,b):
    x=[a,b]
    for _ in range(3):x.append(add(mul((-1,1),x[-1]),neg(x[-2])))
    return tuple(x)
def read_node(code):
    assert len(code)==14 and all(type(x)==int for x in code)
    j=code[0]
    assert 0<=j<10
    arrays=[five(tuple(code[t:t+2]),tuple(code[t+2:t+4])) for t in (1,5,9)]
    return j,*arrays

def central(z):
    j,d,p,q=z
    return ((j+5)%10,tuple(add(add(w,w),neg(x))for x,w in zip(d,co)),
            tuple(map(neg,p)),tuple(map(neg,q)))

def rotate(z,b):
    j,*rest=z
    return ((j+b)%5+(5 if j>=5 else 0),
            *(tuple(v[(i+b)%5] for i in range(5))for v in rest))

def shift(z,conjugate,inverse):
    j,d,p,q=z
    X=tuple(map(neg,co)) if inverse else co
    Y=sn if conjugate!=inverse else tuple(map(neg,sn))
    return j,d,tuple(map(add,p,X)),tuple(map(add,q,Y))

def triples(z,a):
    # The pair of other sites for each of the six choices at z.
    w=central(z)
    for t in (z,w):
        for bar in (False,True):
            yield w,rotate(shift(t,bar,False),-a if bar else a)
    for bar in (False,True):
        v=shift(rotate(z,a if bar else -a),bar,True)
        yield v,central(v)

def faces(z,base):
    # x0=(p+q r)/(p+q), or (phi+r)/(phi+1) for special codes.
    j,*rest=z
    p,q=base
    assert (p>0 and q>=0) or (p==-1 and q in (-1,1))
    A,B=((p,0),(q,0)) if p>0 else (F,I)
    den=add(A,B)
    for k in range(5):
        u=(j+k)%5
        e,f=co[u],co[(u+1)%5]
        if j>=5:e,f=neg(e),neg(f)
        start=add(mul(A,e),mul(B,f))
        row=tuple(mul(den,V[k])for V in rest)+(add(mul(F,den),start),)
        drift=0 if p>0 else q*sgn(add(f,neg(e)))
        if not drift:drift=-sgn(start)
        assert drift
        yield row,drift>0

def verify_leaf(a,conditions,base,proof):
    assert proof and proof[-1][-1]==-1
    ok=polytope(conditions)
    used=set()
    def outside(z):
        return any(ok(tuple(map(neg,row)),not closed)for row,closed in faces(z,base))
    for i,line in enumerate(proof):
        z=read_node(line);choice=line[-1]
        assert z not in used
        assert all(ok(row,closed)for row,closed in faces(z,base))
        cand=list(triples(z,a))
        assert len(cand)==6
        for j,(p,q)in enumerate(cand):
            if j==choice:continue
            assert p in used or q in used or outside(p) or outside(q)
        if choice==-1:
            assert i==len(proof)-1
        else:
            assert 0<=choice<6
            p,q=cand[choice]
            assert p not in used and q not in used and len({z,p,q})==3
            used.update([z,p,q])

def verify(a,tree):
    conditions=[]
    for j,bound in enumerate((1,2,4)):
        for val in (-1,1):
            v=[O,O,O,(bound,0)]
            v[j]=(val,0);conditions.append((tuple(v),True))
    counts=Counter();depth=Counter();it=iter(tree)
    def walk(cond):
        row=next(it)
        if row[0]==0:
            assert len(row)==10 and row[9] in (0,1)
            normal=tuple((row[j],row[j+1])for j in (1,3,5,7))
            closed=bool(row[9])
            walk(cond+[(normal,closed)])
            walk(cond+[(tuple(map(neg,normal)),not closed)])
        else:
            assert row[0]==1
            verify_leaf(a,cond,row[1:3],row[3:])
            counts[len(row)-3]+=1;depth[len(cond)-6]+=1
    walk(conditions)
    assert next(it,None) is None
    assert sum(counts.values())*2==len(tree)+1
    print('a =',a,'leaves =',sum(counts.values()),'max depth =',max(depth),
          'steps per leaf =',dict(sorted(counts.items())),flush=True)

if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('d2_cert.json').read_text())
    assert len(data)==2
    for i,t in enumerate(data,1):verify(i,t)
    print('All verification checks passed.')
