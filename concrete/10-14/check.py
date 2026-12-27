"""Exact standalone verifier for a regular decagon in fourteen parts.

Let r=exp(pi*i/5), f=r+conj(r). A quadruple denotes a+b*f+(c+d*f)*r.
No trigonometry, approximation or third-party libraries are needed.
"""
from collections import Counter
from pathlib import Path
import sys


def require(test, msg):
    if not test:
        raise ValueError(msg)


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def turn(p,j):
    a,b,c,d=p
    for _ in range(j%10):
        a,b,c,d=-c,-d,a+d,b+c+d
    return a,b,c,d


def mirror(p):
    a,b,c,d=p
    return a+d,b+c+d,-c,-d


def cross(p,q):
    # Determinant divided by sin(pi/5), in the real basis (1,f).
    a,b,c,d=p
    e,f,g,h=q
    return a*g+b*h-c*e-d*f, a*h+b*g+b*h-c*f-d*e-d*f


def sign(pair):
    a,b=pair
    u=2*a+b
    if u*b>=0:
        return (u+b>0)-(u+b<0)
    return (1 if u>0 else -1)*(1 if u*u>5*b*b else -1)


def orient(a,b,c):
    return sign(cross(sub(b,a),sub(c,a)))


def between(p,u,v):
    return all(sign(sub(p,u)[i:i+2])*sign(sub(p,v)[i:i+2])<=0 for i in (0,2))


def intersects(a,b,c,d):
    s,t=orient(a,b,c),orient(a,b,d)
    u,v=orient(c,d,a),orient(c,d,b)
    return (s*t<0 and u*v<0 or s==0 and between(c,a,b)
            or t==0 and between(d,a,b) or u==0 and between(a,c,d)
            or v==0 and between(b,c,d))


def sides(poly):
    return zip(poly,poly[1:]+poly[:1])


def area(polys):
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
    require(sign(area([poly]))>0,'incorrect orientation')
    edges=list(sides(poly))
    for i,(a,b) in enumerate(edges):
        require(orient(poly[i-1],a,b)!=0,'folded edge or straight angle')
        for j in range(i+2,n):
            if i==0 and j==n-1:
                continue
            require(not intersects(a,b,*edges[j]),'self-intersection')


def maps():
    for j in range(10):
        yield j,1,False
    for j in (0,5):
        yield j,1,True
        yield j+2,-1,True


def transform(p,j,e,offset):
    a,b,c,d=p
    p=(a+2*offset,b,c,d)
    return turn(mirror(p) if e<0 else p,j)


def boundary(polys):
    axes=[turn(w,j) for j in range(5) for w in ((1,0,0,0),(1,0,1,0))]
    changes=Counter()
    for poly in polys:
        for x,y in sides(poly):
            z=sub(y,x)
            names=[i for i,v in enumerate(axes) if cross(v,z)==(0,0)]
            require(len(names)==1,'unknown segment direction')
            changes[names[0],x]+=1
            changes[names[0],y]-=1
    return {k:v for k,v in changes.items() if v}


def read(path):
    polys=[]
    for line in Path(path).read_text(encoding='utf8').splitlines():
        row=list(map(int,line.split()))
        require(row and len(row)%4==0,'data error')
        polys.append([tuple(row[i:i+4]) for i in range(0,len(row),4)])
    require(polys,'empty tile')
    return polys


def frame():
    return [turn((-14,14,0,0),j) for j in range(10)]


def audit(path):
    polys=read(path)
    for p in polys:
        simple(p)
    P=frame()
    simple(P)
    ap=area(polys)
    require(tuple(14*c for c in ap)==area([P]),'inconsistent areas')
    outline=boundary(polys)
    A=Counter(boundary([P]))
    motions=list(maps())
    require(len(motions)==14,'wrong number of copies')
    for j,e,offset in motions:
        for (i,p),v in outline.items():
            key=(2*j+e*i)%10,transform(p,j,e,offset)
            A[key]-=e*v
    require(not any(A.values()),'boundary mismatch')
    return len(polys),sum(map(len,polys)),ap


if __name__=='__main__':
    path=sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('polygons.txt')
    count,vertices,ap=audit(path)
    print(f'OK. 10 sides, 14 congruent copies, {count} simple polygons, {vertices} vertices per copy.')
    print('Twice the area of one copy divided by sin(pi/5) is',ap,'in the basis (1,f).')
    print('All directional endpoint counts cancelled.')
