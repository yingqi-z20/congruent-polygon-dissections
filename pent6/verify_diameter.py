"""Testing the largest possible diameter in equal dissections of a regular pentagon."""
from itertools import combinations,product
from collections import Counter
from functools import lru_cache


if not __debug__:raise RuntimeError('Run with assertions enabled.')
# Placement (j,b,d) is r^j C^b J^d. Reduce by left D5 and right C,J.
def canonical(S):
    return min(tuple(sorted(((x+h*j)%5,b^q,d^t)for j,b,d in S))
               for h in (1,-1) for x in range(5) for q,t in product(range(2),repeat=2))
group=list(product(range(5),range(2)))
def families(a,b):
    # Normalize any one direct D5 member (d=0) to be the identity.
    seen=set()
    for A in combinations(group[1:],a-1):
        SA=tuple((j,k,0)for j,k in (group[0],)+A)
        for B in combinations(group,b):
            S=SA+tuple((j,k,1)for j,k in B)
            key=canonical(S)
            if key not in seen:
                seen.add(key);yield S

def candidates():
    # Orbit equation a*i+b*j=10, average i=j=10/(a+b).
    for a in range(1,11):
        for b in range(1,a):
            k=a+b
            if 10%k==0:continue
            values=[i for i,j in product(range(11),repeat=2)if a*i+b*j==10]
            if values and min(values)*k<=10<=max(values)*k:
                yield a,b

# Motions (j,b,d,offset) represent
# (-1)^d r^j C^b x + sum(offset[t] r^t), with offset[4]=0.
Z=(0,)*5
def norm(A):
    return tuple(t-A[-1]for t in A)
def origin(j,b,d):
    return j,b,d,Z
@lru_cache(150000)
def move(M,v,inverse=False):
    j,b,d=M;i,c,e,vect=v
    # M = r^j C^b J^d, J(x)=(r+r^-1)-x
    h=(-1)**b
    if inverse:j=(-h*j)%5
    i=(j+h*i)%5
    vec=tuple(vect[h*(l-j)%5]for l in range(5))
    if d:
        a=0 if inverse else j
        vec=tuple(int((l-a)%5 in (1,4))-t for l,t in enumerate(vec))
    return i,b^c,d^e,norm(vec)

# 2 Re(r^j) = a+b phi.
co=((2,0),(-1,1),(0,-1),(0,-1),(-1,1))
def sign(a,b):
    t=2*a+b
    if b*b*5>t*t:return 1 if b>0 else -1
    return (t>0)-(t<0)
@lru_cache(30000)
def proj(m,k):
    return tuple(sum(m[j]*co[(j+k)%5][t]for j in range(5))for t in (0,1))
@lru_cache(100000)
def good(v,base):
    p,q=base
    i,c,e,m=v;n=p+q
    for k in range(5):
        a,b=co[(i+k)%5]
        u,w=co[(i+k+(-1)**c)%5]
        a=(p*a+q*u)*(-1)**e
        b=(p*b+q*w)*(-1)**e
        x,y=proj(m,k)
        s=sign(a+n*x,b+n*(y+1))
        if s<0:return False
        if not s:
            f=sign(a,b)
            assert f
            if f>0:return False
    return True

def build(S,base,D):
    index={};sites=[];rows=[];options={};sets=[]
    def site(v):
        if v not in index:
            index[v]=len(index)
            sites.append(v)
        return index[v]
    for j,b,d in product(range(5),range(2),range(2)):
        z=origin(j,b,d)
        if good(z,base):site(z)
    for _ in range(D+1):
        for i in range(len(rows),len(sites)):
            z=sites[i]
            row=[]
            for M in S:
                q=move(M,z,True)
                if q not in options:
                    V=[]
                    for N in S:
                        v=move(N,q)
                        if not good(v,base):break
                        V.append(v)
                    if len(V)==len(S):
                        assert len(set(V))==len(S)
                        options[q]=len(sets)
                        sets.append(tuple(site(v)for v in V))
                    else:options[q]=None
                v=options[q]
                if v is not None:
                    assert i in sets[v]
                    row.append(v)
            if not row:return [[]],[],len(sites)
            rows.append(row)
    return rows,sets,len(sites)

def solve(rows,sets,n,budget=200):
    # Test exact cover for the first len(rows) sites.
    # At most one selected candidate at each other site.
    adj=[0]*n
    for i,s in enumerate(sets):
        for j in s:adj[j]|=1<<i
    assert all(adj[i]==sum(1<<x for x in z)for i,z in enumerate(rows))
    if not rows[0]:return 0,0
    conflicts=[];covers=[]
    for t in sets:
        v=0
        for x in t:v|=adj[x]
        conflicts.append(v)
        covers.append(sum(1<<x for x in t))
    nodes=0
    def rec(U,A):
        nonlocal nodes
        nodes+=1
        if nodes>budget:return 2
        while U:
            low=99;best=0;r=U
            while r:
                j=r&-r;r-=j
                options=adj[j.bit_length()-1]&A
                size=options.bit_count()
                if not size:return 0
                if size<low:low=size;best=options
                if size==1:break
            if low>1:
                while best:
                    k=best&-best;best-=k;i=k.bit_length()-1
                    v=rec(U&~covers[i],A&~conflicts[i])
                    if v:return v
                return 0
            i=best.bit_length()-1
            U&=~covers[i];A&=~conflicts[i]
        return 1
    ans=rec((1<<len(rows))-1,(1<<len(sets))-1)
    return ans,nodes

def exclude(S):
    # 0 means an exhaustive contradiction. 1 and 2 never count as proof.
    for d in range(5):
        for base in ((1,0),(4,1)):
            rows,sets,n=build(S,base,d)
            state,nodes=solve(rows,sets,n)
            if state==0:return d,nodes
    raise AssertionError(S)

def main():
    pairs=list(candidates())
    print("Candidate pairs with k not dividing 10:",pairs)
    total=0
    for a,b in pairs:
        if a+b==15:
            assert (a,b)==(10,5)
            continue
        levels=Counter();maxnodes=0
        for S in families(a,b):
            depth,nodes=exclude(S)
            levels[depth]+=1
            maxnodes=max(maxnodes,nodes)
        total+=sum(levels.values())
        print("a,b =",a,b,"families =",sum(levels.values()),
              "depth distribution =",dict(sorted(levels.items())),
              "max search nodes =",maxnodes)
    print("Verified",total,"families.")
    print("Allowed by the exclusion: k in {1,2,5,10,15}.")
if __name__=='__main__':main()
