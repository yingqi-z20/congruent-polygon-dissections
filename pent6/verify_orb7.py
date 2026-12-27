"""Verify the order-seven case of the common-center six-piece theorem.
Only Python 3.9+ is required.  The small tree is orb7_cert.json.
"""
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
from functools import lru_cache
from itertools import combinations
# t=2 cos(2pi/7), t^3=1+2t-t^2
O=(0,0,0);I=(1,0,0);T=(0,1,0)
def add(a,b):return a[0]+b[0],a[1]+b[1],a[2]+b[2]
def neg(a):return -a[0],-a[1],-a[2]
def sub(a,b):return add(a,neg(b))
def scale(a,x):return a[0]*x,a[1]*x,a[2]*x
def mul(a,b):
 x,y,z=a;d,e,f=b
 g=y*f+z*e-z*f # t^3 coefficient after t^4=t+2t^2-t^3
 return x*d+g,x*e+y*d+z*f+2*g,x*f+y*e+z*d+2*z*f-g
@lru_cache(maxsize=100000)
def sgn(x):
 if x==O:return 0
 a,b,c=x;i,h=1,1
 while True:
   L=a*h*h+b*h*(i+(b<0))+c*(i+(c<0))**2
   if L>0:return 1
   H=a*h*h+b*h*(i+(b>0))+c*(i+(c>0))**2
   if H<0:return -1
   i=2*i+1;h*=2
   if i**3+i*i*h-2*i*h*h-h**3>0:i-=1
def dot(r,x):return add(add(mul(r[0],x[0]),mul(r[1],x[1])),mul(r[2],x[2]))
@lru_cache(maxsize=150000)
def test(r,x):return sgn(dot(r,x))
def meet(u,v):
    p=tuple(sub(mul(u[i-2],v[i-1]),mul(u[i-1],v[i-2]))for i in range(3))
    if not sgn(p[2]):return None
    return p if sgn(p[2])>0 else tuple(map(neg,p))

def vertices(faces):
    pts=[]
    for (u,_),(v,_) in combinations(faces,2):
        p=meet(u,v)
        if p and all(test(f,p)>=0 for f,_ in faces):
            pts.append(p)
    assert pts
    strict=[r for r,c in faces if not c]
    assert all(any(test(r,p)>0 for p in pts)for r in strict)
    return pts,strict

def holds(r,closed,points,strict):
    tight=[]
    for p in points:
        s=test(r,p)
        if s<0:return False
        if s==0:tight.append(p)
    return (closed or not tight or
            any(all(test(f,p)==0 for p in tight)for f in strict))

def seq(a,b):
 z=[a,b]
 for i in range(7):z.append(sub(mul(T,z[-1]),z[-2]))
 assert z[7:]==[a,b]
 return tuple(z[:7])
co=seq(scale(I,2),T)
si=seq(O,I)
@lru_cache(None)
def slot(ell,w,j):
 p=[int(h)for h in w[1:]]
 if w[0]=='-':p.insert(0,0)
 sign=(-1)**len(p)
 out=[]
 for k in range(7):
    v=(k+j)%7
    x=sub(co[k],co[v])
    y=sub(si[v],scale(si[k],sign))
    for i,h in enumerate(p):y=sub(y,scale(si[v-h],2*(-1)**i))
    t=co[(v+ell)%7]
    out.append(((x,y,sub(t,co[3])),sgn(t)<0))
 return tuple(out)
STATES={0}
for j in range(7):
 mask=sum(1<<((j+h)%7)for h in range(3))
 STATES|={a|mask for a in STATES if not a&mask}

def contradiction(faces,ell,words):
    pts,strict=vertices(faces)
    assert 0<=ell<7 and words
    assignments={}
    links=set()
    for w in words:
        assert w[0] in "+-" and all(h in "0123456" for h in w[1:])
        inside=outside=0
        for j in range(7):
            line=slot(ell,w,j)
            if all(holds(r,c,pts,strict)for r,c in line):inside|=1<<j
            if any(holds(tuple(map(neg,r)),not c,pts,strict)for r,c in line):outside|=1<<j
        assert not inside&outside
        assignments[w]=[t for t in STATES if not t&outside]
        for j in range(7):
            if inside&(1<<j) and w+str(j) in words:
                links.add((w,w+str(j),1<<j))
    if "+" in words and "-" in words:links.add(("+","-",1))
    while True:
        changed=False
        for u,v,b in links:
            for a,c in ((u,v),(v,u)):
                keep=[t for t in assignments[a]if any((t^s)&b for s in assignments[c])]
                if not keep:return True
                if len(keep)<len(assignments[a]):
                    assignments[a]=keep
                    changed=True
        if not changed:return False

def main():
    data=json.loads(Path(__file__).with_name("orb7_cert.json").read_text())
    cases=depth=stars=0
    stream=iter(data)
    def walk(faces):
        nonlocal cases,depth,stars
        line=next(stream)
        if len(line)==2:
            ell,words=line
            assert contradiction(faces,ell,words)
            cases+=1
            depth=max(depth,len(faces)-4)
            stars=max(stars,len(words))
            return
        x,y,z,c=line
        row=tuple(tuple(v)for v in (x,y,z))
        assert type(c)==bool and all(len(v)==3 and all(type(a)==int for a in v) for v in row)
        walk(faces+[(row,c)])
        walk(faces+[(tuple(map(neg,row)),not c)])
    walk([((I,O,scale(I,4)),True),((neg(I),O,scale(I,4)),True),
          ((O,I,O),False),((O,neg(I),scale(I,8)),True)])
    assert next(stream,None) is None and len(data)==cases*2-1
    print("Verified",cases,"leaves. Maximum depth",depth,"maximum number of orbits",stars)

if __name__=="__main__":main()
