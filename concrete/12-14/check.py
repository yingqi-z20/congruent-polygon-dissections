"""Independent exact check for the regular dodecagon in fourteen parts.

One row per closed polygon of Q. Consecutive integer quadruples encode
(a+b*sqrt(3), c+d*sqrt(3)). All tests below are over the integers.
"""
from collections import Counter
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sub(p,q):
    return tuple(x-y for x,y in zip(p,q))


def turn(p,j):
    # Multiply by the 30-degree rotation j times.
    a,b,c,d=p
    for _ in range(j%12):
        v=(3*b-c, a-d, a+3*d, b+c)
        require(all(z%2==0 for z in v), 'inexact turn')
        a,b,c,d=(z//2 for z in v)
    return a,b,c,d


def cross(p,q):
    a,b,c,d=p
    e,f,g,h=q
    return a*g+3*b*h-c*e-3*d*f, a*h+b*g-c*f-d*e


def sign(pair):
    a,b=pair
    if a*b>=0:
        return (a+b>0)-(a+b<0)
    return (1 if a>0 else -1)*(1 if a*a>3*b*b else -1)


def orient(p,q,r):
    return sign(cross(sub(q,p),sub(r,p)))


def on_segment(x,p,q):
    # x is known to be on the line.
    return all(sign(sub(x,p)[j:j+2])*sign(sub(x,q)[j:j+2])<=0 for j in (0,2))


def intersects(p,q,u,v):
    a,b=orient(p,q,u),orient(p,q,v)
    if a*b>0:
        return False
    c,d=orient(u,v,p),orient(u,v,q)
    return (a*b<0 and c*d<0 or a==0 and on_segment(u,p,q)
            or b==0 and on_segment(v,p,q) or c==0 and on_segment(p,u,v)
            or d==0 and on_segment(q,u,v))


def sides(poly):
    return zip(poly,poly[1:]+poly[:1])


def area2(polys):
    a=b=0
    for poly in polys:
        for p,q in sides(poly):
            x,y=cross(p,q)
            a+=x
            b+=y
    return a,b


def simple(poly):
    n=len(poly)
    require(n>=3 and len(set(poly))==n,'degenerate polygon')
    require(sign(area2([poly]))>0,'wrong orientation')
    edges=list(sides(poly))
    for i,(p,q) in enumerate(edges):
        require(orient(poly[i-1],p,q)!=0,'straight or folded corner')
        for j in range(i+2,n):
            if i==0 and j==n-1:
                continue
            require(not intersects(p,q,*edges[j]),'self-intersection')


def move(p,j,reflected,offset):
    if offset:
        a,b,c,d=turn(p,1)
        p=a+12,b,c,d
    if reflected:
        p=p[0],p[1],-p[2],-p[3]
    return turn(p,j)


def maps():
    for i in range(4):
        for reflected in (False,True):
            yield 3*i,reflected,False
    for i in range(3):
        for reflected in (False,True):
            yield 4*i+2*reflected,reflected,True


def read(path):
    result=[]
    for line in Path(path).read_text(encoding='utf8').splitlines():
        row=list(map(int,line.split()))
        require(row and len(row)%4==0,'malformed row')
        result.append([tuple(row[i:i+4]) for i in range(0,len(row),4)])
    require(result,'empty part')
    return result


def boundary(polys):
    # Fixed unoriented axes. A directed segment [p,q] contributes +1 at p
    # and -1 at q, also when we traverse the axis in the negative direction.
    axes=[turn((2,0,0,0),j) for j in range(6)]
    counts=Counter()
    for poly in polys:
        for p,q in sides(poly):
            z=sub(q,p)
            key=[j for j,w in enumerate(axes) if cross(z,w)==(0,0)]
            require(len(key)==1,'unexpected edge direction')
            counts[key[0],p]+=1
            counts[key[0],q]-=1
    return {p:w for p,w in counts.items() if w}


def audit(path):
    proto=read(path)
    for poly in proto:
        simple(poly)
    # The vertex (42,42*tan(15 degrees)) is in the first quadrant.
    frame=[turn((42,0,84,-42),j) for j in range(12)]
    simple(frame)
    tile=area2(proto)
    require(tuple(14*v for v in tile)==area2([frame]),'area mismatch')
    base=boundary(proto)
    moves=list(maps())
    require(len(moves)==14,'wrong number of motions')
    counts=Counter(boundary([frame]))
    for j,reflected,offset in moves:
        for (i,p),w in base.items():
            k=(j+(-1 if reflected else 1)*(i+offset))%6
            counts[k,move(p,j,reflected,offset)]+=w if reflected else -w
    require(all(v==0 for v in counts.values()),'some endpoint counts did not cancel')
    return len(proto),sum(map(len,proto)),tile


if __name__=='__main__':
    path=sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('polygons.txt')
    count,vertices,area=audit(path)
    print(f'OK. 12 sides, 14 congruent copies, {count} simple polygons, {vertices} vertices per copy.')
    print(f'Twice the area of one copy is {area[0]} + ({area[1]}) sqrt(3).')
    print('All directional endpoint counts cancelled.')
