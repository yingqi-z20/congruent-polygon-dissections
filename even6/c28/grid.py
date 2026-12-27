from radius import *
from collections import defaultdict
sys.path.insert(0,'../c24c')
from cuts import Grid
V=w
class G(Grid):
 def __init__(s,sr,j,z,P,D):
  s.p=7;s.q=4;s.z=z;s.V=V;s.sr=sr;s.cy=j==1;s.mode=j;s.tr=j//2
  s.A=P[-1];s.D=D;s.N=1;s.phase=1
  s.r=[t*cos(pi/28)for t in (D,*P)]
  s.h={j:{}for j in range(11)};s.initial=[]
  s.w={'D':D}
  for j,t in enumerate(P):s.w['ABC'[j]]=t*(-1)**(len(P)-j)
  for g in range(11):
   for j,t in enumerate(s.r):
    if j or g>=7:
     for k in [1,-1]:
      r=round(t*k,9);s.h[g][r]=t*k;s.initial.append((g,r,'+-'[k==-1]+'DABC'[j]))
  def dst(i):return 7+(i%2+2*(i//28)if s.cy else(i-s.tr*(i//28))%4)
  s.shifts=[((i-sr*(i//28))%7,dst(i),V**i*(z if i<28 else z.conjugate()))for i in range(56)]
  s.edges=[(g,h,u.real)for g,h,u in s.shifts]
 def sc(s):
  gs=s.groups();b=sum(abs(sum((1 if c[0]=='+'else -1)*s.w[c[1]]for _,c in group))for group in gs)/2
  return len(gs),round(b,4),sum(len(s.h[j])for j in range(7))//7
def get(i,s,j):
 p=read()[i];t=p[-1]
 return G(s,j,1,[v/t for v in p[-2]],1/t)
def show(m):
 print(m.sr,m.mode,m.z.real,m.z.imag,len(m.r)-1,*m.r[1:],m.r[0])
 for j in range(7):
  for t in sorted(m.h[j].values()):print(j,t)
if __name__=='__main__':
 dep,i,s,j=map(int,sys.argv[1:]);m=get(i,s,j)
 for k in range(dep):m.grow()
 show(m)
