from trim import *
import itertools
KS=(1,3,5,9,11,13)
M=tuple(tuple(cos(i*j*pi/14)for i in range(1,7))for j in KS)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def point(q):return tuple(dot(a,q)for a in M)
def emb(z):return tuple(sum(x*cos(i*j*pi/14) for i,x in enumerate(z))/2 for j in KS)
def back(c):
 x=tuple(2*dot(t,c)/7 for t in zip(*M))
 d=2*(x[1]-x[3]+x[5])
 return x[0],x[1]+d,x[2],x[3]-d,x[4],x[5]+d
def mst(Y):
 W=[(0.,)*5];out=[]
 for i in range(len(Y)):
  _,k,a,b=min((dist(a,b),j,a,b)for j,y in enumerate(Y)for a in W for b in (y,tuple(-x for x in y)))
  W.append(b);Y.pop(k)
  out.append((a,b))
 return out
def dist2(q,a,b):
 x=sub(q,a);d=sub(b,a)
 t=min(1,max(0,dot(x,d)/dot(d,d)))
 return sum((u-t*v)**2 for u,v in zip(x,d))
def walk(a,b,r):
 k=ceil(dist(a,b))
 seen=set();R2=r*r+1.95**2+.25+1e-9
 for h in range(k+1):
  c=back((0.,)+tuple((u*(k-h)+v*h)/k for u,v in zip(a,b)))
  w=[sqrt((6 if i%2 else 2)*R2/7)for i in range(6)]
  for q in itertools.product(*(range(ceil(t-v),floor(t+v)+1)for t,v in zip(c,w))):
   if q in seen:continue
   seen.add(q)
   u=point(q)
   if abs(u[0])>1.95+1e-9:continue
   if dist2(u[1:],a,b)<=r*r+1e-10:yield q,u[0]
def levels(r,i=9):
 x=read()[i]
 Y=[emb(a)[1:]for a in x[3]+[scale(x[4],11)]]
 T=mst(Y)
 L={}
 for a,b in T:
  for q,x in walk(a,b,r):
   L[q]=x;L[tuple(-t for t in q)]=-x
 return L
def generate(r,base=1,d=3,pt=.001,t=9,s=3,j=4):
 a=trim(get(t,s,j),base,1)
 L=levels(r,t)
 for x in L.values():
  for g in range(7):a.h[g][round(x,9)]=x
 print('tube',r,'levels',len(L),'base',a.sc(),file=sys.stderr)
 m=trim(get(t,s,j),d,1)
 show(a);print(-2,0)
 old=0;nn=0;total=0
 for g in range(7):
  for h,(x,R) in m.parts[g].items():
   if h in a.h[g]:old+=1;continue
   for u,v in R:
    print(g,x,u-pt,v+pt);nn+=1;total+=v-u
 print('depth',base,d,'old',old,'seg',nn,'length',total,file=sys.stderr)
if __name__=='__main__':
 generate(float(sys.argv[1]),*map(int,sys.argv[2:4]),*map(float,sys.argv[4:5]),*map(int,sys.argv[5:]))
