"""Small coordinate diagrams for the mathematical chapters."""
from cmath import exp
from math import pi, sin, cos
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"review"))
from diagrams import (Sheet, teal, mid, pale, cream, ink, gray, edge, rust,
                      white, roots, turn, triangle, circle, seam)


def atlas(out):
    """Seven radial spokes and all three chord orbits."""
    s=Sheet(out/"atlas.pdf",480,352)
    o=240+176j
    r=130
    points=roots(o,r,7)
    for size in [r,r+16]:
        s.circ(o,size,None,edge,.72)
    s.path(points,teal,1.8,pale,close=True)
    for j in range(7):
        z=points[j]
        s.path([z,points[(j+2)%7]],mid,.78)
        s.path([z,points[(j+3)%7]],teal,.9)
        s.path([o,z],gray,.5,dash=(1.4,3.4))
    for k in range(42):
        v=exp(1j*turn*k/42)
        a=144 if k%6==0 else 149
        b=162 if k%6==0 else 155
        s.path([o+a*v,o+b*v],teal if not k%6 else edge,
               1.8 if k%6==0 else .85)
    s.path([o-217, o+217],rust,1.05,dash=(5,4))
    s.path([points[0],points[3],points[6]],rust,1.55)
    for j,z in enumerate(points):
        s.circ(z,3.8,rust if j in (0,3,6) else teal,white,.9)
    s.circ(o,2.7,ink)
    s.text(o-8-12j,"0",10,ink)
    s.text(o+172+12j,"1",11,ink)
    s.arc(o,41,0,turn/7,rust,1.35)
    s.text(o+63+30j,"2π/7",11,rust,"Strong")
    for j,k in [(1,1),(2,-1)]:
        x=points[k]
        y=x+79+18j*k
        s.path([x+5+k*1j,x+35+18j*k,y-15],teal,.9)
        s.text(y,"r",14,teal,"Math")
        if k<0:
            s.text(y+10+7j,"-1",8.8,teal)
    s.save()


def intercept(out):
    s=Sheet(out/"intercept.pdf",460,141)
    a=25+27j
    e=a+410
    p=a+97
    q=a+227
    s.path([a,e],ink,1.45)
    s.path([p,q],rust,3.2)
    s.path([a+1j*10,e+1j*10],edge,.65,dash=(2,3))
    s.vec(q,q+114*exp(1j*turn/7),teal,1.55,6)
    s.arc(q,36,0,turn/7,rust,1.1)
    s.text(q+55+21j,"2π/7",10,rust)
    s.text(q+75+96j,"w",12,teal,"Math")
    s.vec(a+267+10j,a+399+10j,gray,1,5)
    s.text(e+12j,"e",11,gray,"Math")
    for pt,tx in [(a,"0"),(p,"a"),(q,"t"),(e,"1")]:
        s.circ(pt,3,ink if pt in (a,e) else rust,white,.5)
        s.text(pt-15j,tx,11,ink,"Math" if pt in (p,q) else "Roman")
    s.path([p+21j,p+53j,q+53j,q+21j],edge,.85,dash=(3,2))
    s.vec(p+44j,q+44j,rust,1.1,5)
    s.vec(q+44j,p+44j,rust,1.1,5)
    s.text((p+q)/2+68j,"t - a",12,rust,"Math")
    s.save()


def transfer(out):
    s=Sheet(out/"transfer.pdf",460,126)
    for j in range(5):
        x=34+j*98
        tint=teal if j<4 else rust
        s.text(x+110j,"j = "+str(j),9,tint,"Strong")
        for y,label in [(81,"x"),(45,"y")]:
            p=x+y*1j
            s.circ(p,12.8,cream if j==4 else pale,tint,1)
            s.text(p-2,label,11,tint,"Math")
            s.text(p+5-4j,str(j%4),7,tint)
        if j<4:
            s.vec(x+20+63j,x+78+63j,gray,.95,5.1)
            s.text(x+48+77j,"P",11,ink,"Math")
            s.text(x+54+73j,str(j),7,ink)
    s.path([426+26j,426+10j,34+10j],mid,1,dash=(4,2.5))
    s.vec(34+10j,34+27j,mid,1,4.5)
    s.save()


def modes(out):
    s=Sheet(out/"modes.pdf",460,144)
    for y,start in [(110,39),(57,18)]:
        for j in range(7):
            p=35+j*65+y*1j
            if j<6:
                s.path([p,p+65],edge,.85)
            c=rust if j in (2,4) else teal if j%2 else gray
            s.circ(p,10 if j in (2,4) else 6,
                   cream if j in (2,4) else white,c,1.2)
            s.text(p+18j,str((start+j)%42),10,c,"Strong")
            if j in (2,4):
                s.text(p,"a" if j==2 else "b",10,c,"Math")
    # Seven two-dimensional observation windows
    for i in range(7):
        x=35+i*65
        s.path([x-12+21j,x-12+9j,x+12+9j,x+12+21j],
               teal if i else rust,1.05)
        for h in (-6,6):
            s.circ(x+h+18j,2.5,rust if i==0 else teal)
    s.save()


def vertices(out):
    s=Sheet(out/"vertices.pdf",460,163)
    o=107+80j
    v=roots(o,68,7)
    s.circ(o,68,None,mid,.85)
    s.path(v,teal,1.1,pale,close=True)
    for a in (1,6):
        s.vec(v[0],v[a],rust,1.4,5)
    s.path([o-70,v[0]+7],edge,.6,dash=(3,2))
    s.text(v[0]+11,"1",10,ink)
    for p in v:
        s.circ(p,2.6,teal)
    s.circ(o,2.2,ink)
    p=393+80j
    for z in (v[1]-v[0],v[-1]-v[0]):
        s.path([p,p+1.24*z],rust,1.12)
    w=p-104+38j
    s.vec(p,w,teal,1.8,6)
    s.path([p,p-133],gray,.8,dash=(3,2))
    s.path([w,w-38j],mid,.8,dash=(2,2))
    s.path([w-31j,w-31j+8,w-38j+8],mid,.9)
    s.arc(p,27,pi/2+pi/7,pi,rust,1)
    s.text(p-43+37j,"5π/14",10,rust)
    s.text(p+8-14j,"1",11,ink)
    s.text(w-9+10j,"1 + v",11,teal,"Math")
    s.text(p-56+10j,"v",10,teal,"Math")
    s.text((w+p)/2-29j,"-Re(v)",10,gray,"Math")
    s.save()


def slots(out):
    s=Sheet(out/"slots.pdf",460,115)
    # A valid representative of F for the two-interval illustration.
    x=1/30
    y=(4+x)/5
    def point(u):return 48+377*(u+x)
    lo,hi=-x,1-y
    l2,h2=hi+2/7,5/7-x
    s.vec(19+49j,445+49j,edge,1.1)
    for l,h in [(lo,hi),(l2,h2)]:
        s.path([point(l)+49j,point(h)+49j],teal,3)
        for t in (l,h):
            s.circ(point(t)+49j,3.3,white,teal,1.2)
    for u,title in zip((lo,hi,l2,h2),("-x","1 - y","1 - y + 2/7","5/7 - x")):
        s.text(point(u)+28j,title,9.8,ink,"Math")
    for l,h in [(hi,l2),(h2,lo+1)]:
        s.path([point(l)+59j,point(l)+86j],edge,.7)
        s.path([point(h)+59j,point(h)+86j],edge,.7)
        s.vec(point(l)+77j,point(h)+77j,rust,1,4)
        s.vec(point(h)+77j,point(l)+77j,rust,1,4)
        s.text((point(l)+point(h))/2+93j,"2/7",10.6,rust,"Strong")
    s.circ(point(lo+1)+49j,3.3,white,teal,1.1)
    s.text(point(lo+1)+28j,"1 - x",10,ink,"Math")
    s.save()


def orbit(out):
    s=Sheet(out/"orbit.pdf",460,166)
    o=106+80j
    rad=55
    z=roots(o,rad,3,pi/10)
    s.path([17+80j,201+80j],edge,.8,dash=(3,3))
    s.circ(o,rad,None,edge,.8)
    s.path(z,teal,1.15,pale,close=True)
    s.circ(o,2.5,ink)
    s.text(o+6-9j,"c",10,ink,"Math")
    for i,p in enumerate(z):
        s.circ(p,3.2,teal)
        s.text(o+(p-o)*1.31,["z","Rz","R²z"][i],10,teal,"Math")
    s.arc(o,18,pi/10,pi/10+turn/3,rust,1)
    s.text(o+5+31j,"120°",9,rust)
    s.path([219+18j,219+148j],edge,.65)
    o=248+113j
    step=55-21j
    s.path([o-step*.17,o+3.34*step],edge,1,dash=(2,3))
    for i in range(4):
        p=o+i*step
        s.circ(p,3.2,teal if i==0 else rust)
        if i<3:s.vec(p+4*step/abs(step),p+step-6*step/abs(step),rust,1.1)
        s.text(p+14j,["z","z + d","z + 2d","z + 3d"][i],10,ink,"Math")
    s.text(336+23j,"R²JRJ(z) = z + d",11.2,rust,"Math")
    s.save()


def quad(out):
    s=Sheet(out/"quad.pdf",460,139)
    for i,(l,m,r) in enumerate([(1,1.3,1.6),(1,-1.6,1.2)]):
        p=28+225*i+22j
        f=lambda t:p+177*t+51j*((1-t)**2*l+t*(1-t)*m+t*t*r)
        s.vec(p-6,p+198,edge,.8)
        s.vec(p-6j,p+103j,edge,.8)
        s.path([p+177,p+177+92j],edge,.6,dash=(3,3))
        s.path([f(j/100) for j in range(101)],teal,1.9)
        for k in (0,1):
            s.circ(f(k),2.5,teal)
            s.text(f(k)+11j,"L" if k==0 else "R",10,teal,"Math")
            s.text(p+k*177-11j,str(k),9,gray)
        s.text(p+195-11j,"t",9.3,gray,"Math")
        s.text(p+89+98j,["M ≥ 0","M < 0,  M² < 4LR"][i],10.6,rust,"Strong")
    s.save()


def draw(out):
    for item in (atlas,intercept,seam,transfer,modes,triangle,circle,vertices,slots,orbit,quad):
        item(out)

