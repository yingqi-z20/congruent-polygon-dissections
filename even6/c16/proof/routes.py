"""Exact verification of the paths for (16,20)."""
from field16 import *
from pathlib import Path
from collections import defaultdict

BASE=Path(__file__).resolve().parent
MOVES=(
    (0, (8, 7, 18, 16, 24, 23, 12, 11, 22, 23, 12, 14, 6, 7, 18, 19)),
    (1, (8, 7, 18, 16, 24, 31, 4, 9, 20, 21, 29, 21, 10, 9)),
    (2, (0, 1, 28, 29, 21, 24, 13, 0, 8, 9, 20, 21)),
    (4, (0, 1, 28, 20, 9, 14, 17, 16, 24, 27, 0, 9, 20, 22, 11, 12)),
)
R=4096 # All vertex coordinates are multiplied by R.


Q=10**8
W=Q//25


def compose(i,j):
    return (i+(-1)**(i//16)*j)%16+16*((i//16+j//16)%2)


def less(x,a,b=1):
    return sign(sub(scale(ONE,a),scale(x,b)))>0


def inside(t,r):
    return all(less(norm2(x),(r*R)**2,10**6) for x in t)


def insideQ(t,h):
    return all(less(rot(x,k),h*R,1000) for x in t for k in range(16))


def outsideQ(t,h):
    return any(all(less(neg(rot(x,k)),-h*R,1000) for x in t) for k in range(16))


def interior(t,source,margin=0):
    if source:
        return (insideQ(t,613-margin)
                or (outsideQ(t,2282+margin) and insideQ(t,2707-margin)))
    return ((outsideQ(t,614+margin) and insideQ(t,2281-margin))
            or (outsideQ(t,2708+margin) and insideQ(t,3535-margin)))


def outside(t,r):
    # A common separating half-plane, normal to the sum of the vertices.
    w=add(t[0],add(t[1],t[2]))
    s=scale(norm2(w),4*(r*R)**2)
    for x in t:
        v=dot2(x,w)
        if sign(v)<=0 or sign(sub(scale(product(v,v),10**6),s))<=0:
            return False
    return True


@lru_cache(None)
def interval(x,imag=False):
    # Enclose one coordinate of x/R by [a/Q,(a+1)/Q].
    t=scale(x,Q)
    b=sum(map(abs,t))//R+1
    low,high=-b,b
    while high-low>1:
        mid=(low+high)//2
        if (sign(sub(rot(t,-4),scale(ONE,mid*R))) if imag else sign((t[0]-mid*R,*t[1:])))>=0:
            low=mid
        else:
            high=mid
    return low


def box(t):
    x=[interval(z) for z in t]
    y=[interval(z,True) for z in t]
    return min(x),max(x)+1,min(y),max(y)+1


def bins(b):
    l,r,d,a=b
    for x in range(l//W,r//W+1):
        for y in range(d//W,a//W+1):
            yield x,y


def neighbors(index,b):
    for k in bins(b):
        yield from index.get(k,())


def cover(A,B):
    l,r,d,a=A
    u,v,y,z=B
    return l<=v and r>=u and d<=z and a>=y


def blank_index():
    index=defaultdict(list)
    with (BASE/'holes.txt').open() as f:
        h=int(next(f))
        assert h>0 and Q%h==0
        for row in f:
            _,_,kind,*p=map(int,row.split())
            if kind==1:
                continue
            b=tuple(u*(Q//h) for u in p)
            for j in bins(b):
                index[j].append(b)
    return index


def safe(t,i):
    b=box([canonical(z,i) for z in t])
    return all(not cover(b,v) for v in neighbors(BLANK,b))


def safe_disk(z,i):
    l,r,d,a=box((scale(canonical(z,i),R),))
    t=34*(Q//1000)
    for u,v,y,x in neighbors(BLANK,(l-t,r+t,d-t,a+t)):
        if max(0,u-r,l-v)**2+max(0,y-a,d-x)**2<=t*t:
            return False
    return True


def follow(path):
    # From source layer 0, alternating a forward edge with a reverse edge.
    assert path and len(path)%2==0
    c=0
    z=ZERO
    for j in range(0,len(path),2):
        i,k=path[j:j+2]
        assert 0<=i<32 and 0<=k<32 and src(i)==c
        assert dst(i)==dst(k)
        y=add(z,shift(i))
        x=sub(y,shift(k))
        c=src(k)
        yield i,k,z,y,x,c
        z=x


def check_center():
    assert tuple(c for c,_ in MOVES)==(0,1,2,4)
    for goal,path in MOVES:
        for i,k,z,y,x,c in follow(path):
            assert safe_disk(z,i) and safe_disk(x,k)
            assert interior((scale(y,R),),False,34)
            assert interior((scale(x,R),),True,34)
        assert c==goal
        if c in (2,4):
            assert x==ZERO
        elif c==1:
            assert x==(-3,2,0,0,2,-3,0,0)
            assert less(norm2(x),8*8,10**6)
            exact_quotient(sub(add(x,U[1]),ONE),F)
        else:
            assert x==(-3,0,2,0,-2,0,3,-4)
            assert less(norm2(x),13*13,10**6)
            assert inverse(exact_quotient(x,F))[1]==1


def midpoint(a,b):
    p=add(a,b)
    assert all(x%2==0 for x in p)
    return tuple(x//2 for x in p)


def check_descent():
    rows={}
    bad=[]
    for line in (BASE/'descent.txt').read_text().splitlines():
        key,*edges=line.split()
        assert key not in rows and len(key)<=12
        rows[key]=None if edges==["?"] else tuple(map(int,edges))
    def visit(name,t):
        if name not in rows:
            assert len(name)<12
            a,b,c=t
            d,e,f=midpoint(a,b),midpoint(b,c),midpoint(c,a)
            for j,q in enumerate(((a,d,f),(b,e,d),(c,f,e),(d,e,f))):
                visit(name+str(j),q)
            return
        path=rows.pop(name)
        if path is None:
            assert outside(t,227),name
            bad.append(t)
            return
        if not path:
            assert inside(t,31)
            return
        def move(r):
            return tuple(add(p,scale(r,R)) for p in t)

        for i,k,z,y,x,c in follow(path):
            q=move(x)
            p=move(y)
            assert interior(p,False) and interior(q,True)
            assert safe(move(z),i) and safe(q,k),name
        assert inside(q,227)
        assert all(less(sub(norm2(b),norm2(a)),-R*R,10**6) for a,b in zip(t,q))
    count=len(rows)
    for j in range(4):
        def endpoint(h,k):
            return scale(rot(apex(h),k+1),R)
        a,b=endpoint(A,j),endpoint(A,j+1)
        l,r=endpoint(B,j),endpoint(B,j+1)
        u,v=endpoint(C,j),endpoint(C,j+1)
        visit(chr(65+3*j),(ZERO,a,b))
        visit(chr(66+3*j),(l,u,v))
        visit(chr(67+3*j),(l,v,r))
    assert not rows
    print('total triangles',count,'residual triangles',len(bad))
    return bad


def meets(p,q):
    # Convex triangles have intersecting interiors only if their projections
    # overlap strictly on the normals of all six sides.
    for a,b in ((p,q),(q,p)):
        x,y,z=a
        for x,y,z in ((x,y,z),(y,z,x),(z,x,y)):
            u=sub(y,x)
            direction=cross_sign(u,sub(z,x))
            assert direction
            if not any(cross_sign(u,sub(w,x))==direction for w in b):
                return False
    return True


def feasible(t):
    def hit(a,b):
        if all(less(rot(x,k),a*R,1000) for x in t for k in range(16)):
            return False
        if outsideQ(t,b):
            return False
        return True
    return hit(613,2282) or hit(2707,3536)


def check_finite(bad):
    # A label (g,k) stands for the g-th image of residual triangle k.
    # Include all displacements of any path using two edges between such triangles.
    # Enclose the possible middle positions by triangles, testing necessary conditions.
    idx=[defaultdict(list) for _ in range(8)]
    for h in range(32):
        A=idx[src(h)]
        for k,t in enumerate(bad):
            b=box([action(x,h) for x in t])
            for key in bins(b):
                A[key].append((h,k,b))
    moves=set()
    for i in range(32):
        if src(i):
            continue
        for j in range(32):
            if i!=j and dst(i)==dst(j):
                moves.add((src(j),sub(shift(i),shift(j)),i))
    adj=defaultdict(set)
    for n,t in enumerate(bad):
        a,b,c,d=box(t)
        valid={i:feasible(tuple(add(x,scale(shift(i),R)) for x in t)) for i in SHIFTS}
        for layer,delta,i in moves:
            if not valid[i]:continue
            l,r,u,v=box([scale(delta,R)])
            rect=(a+l,b+r,c+u,d+v)
            for h,k,q in neighbors(idx[layer],rect):
                if cover(q,rect) and meets(tuple(add(x,scale(delta,R)) for x in t),
                                            tuple(action(x,h) for x in bad[k])):
                    adj[n].add((h,k,delta))
    potentials={}
    largest=0
    for j in range(32):
        for n in range(len(bad)):
            if (j,n) in potentials:
                continue
            queue=[(j,n)]
            potentials[j,n]=ZERO
            for g,a in queue:
                for h,k,delta in adj[a]:
                    key=compose(g,h),k
                    value=add(potentials[g,a],action(delta,g))
                    if key not in potentials:
                        queue.append(key)
                        potentials[key]=value
                    assert potentials[key]==value,(key,potentials[key],value)
            largest=max(largest,len(queue))
    print('residual labels',len(potentials),'largest search',largest)


if __name__=='__main__':
    check_parameters()
    BLANK=blank_index()
    check_center()
    check_finite(check_descent())
    print('central moves, descent and residual components OK')
