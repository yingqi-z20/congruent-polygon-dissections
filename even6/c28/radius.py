from math import *
import cmath,sys,pickle
w=cmath.exp(1j*pi/14)
zero=(0,)*12;one=(1,)+(0,)*11
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(x,k):return tuple(a*k for a in x)
def red(x):
 x=list(x)+[0]*max(0,12-len(x))
 for j in range(len(x)-1,11,-1):
  a=x[j]
  for k in range(1,7):x[j-2*k]+=a*(-1)**(k+1)
 return tuple(x[:12])
def prod(x,y):
 u=[0]*23
 for i,a in enumerate(x):
  if a:
   for j,b in enumerate(y):u[i+j]+=a*b
 return red(u)
U=[red([0]*j+[1])for j in range(28)]
assert U[14]==scale(one,-1)
def bar(x):
 z=zero
 for j,a in enumerate(x):z=add(z,scale(U[-j],a))
 return z
def value(x):return sum((w**j).real*a for j,a in enumerate(x))
def sq(x):return prod(x,x)
def mod(x):return tuple(t%2 for t in x)
def bank(k):
 terms=[add(z,bar(z))for z in U]
 D={zero:0};F=[zero]
 for j in range(k):
  L=[]
  for a in F:
   for t in terms:
    z=add(a,t)
    if z not in D:D[z]=j+1;L.append(z)
  F=L
 return D
def search(L=4,J=1):
 d=bank(max(J,L))
 D=[x for x,m in d.items()if m<=J and .245<value(x)<.7]
 W=sorted((value(x),x,m,sq(x),mod(x))for x,m in d.items()if m<=L and -.001<value(x)<11*max(map(value,D)))
 Q={z[3]:z for z in W}
 print('range',len(W),len(D),file=sys.stderr)
 out=[]
 for t in sorted(D,key=lambda x:(d[x],value(x))):
  start=len(out)
  T=11*value(t);total=scale(sq(t),44)
  E=[v for v in W if v[0]<T*.996];s=2*cos(pi/28)/T
  for a,x,h,r,l in E:
   if a>.607*T:break
   Z=add(total,scale(r,-1))
   for b,y,j,q,m in E:
    if b<=a+.04*T:continue
    if b*b/T**2+4/11-(a/T)**2>.996**2:break
    f=Q.get(add(q,Z))
    if not f:continue
    c,z,k,v,n=f
    if c<=b:continue
    if a and not(a<s*T<b or c<s*T<T):continue
    if not a and not b<s*T<c:continue
    if c/T+s<1:continue
    P=[x,y,z] if a else[y,z]
    ok=(l==m and n==zero) or (n==m and l==zero)
    out.append((h+j+k+d[t]*3+6*(not ok),ok,(h,j,k),P,t,[value(g)/T for g in P],s))
  print('d',round(value(t),4),'t',round(s,4),'profiles',len(out)-start,file=sys.stderr)
 return sorted(out)
outname='radii.pickle'
def read():return pickle.load(open(outname,'rb'))
def rows(out):
 for i,t in enumerate(out):
  p=t[-2];s=t[-1]
  for k in range(1,7):
   for j in (1,2,4):
    if k>3 and j in (1,4):continue
    yield (i,len(p),*p,s,0,k,j)
if __name__=='__main__':
 if sys.argv[1]=='gen':
  F=search(*map(int,sys.argv[2:]));pickle.dump(F,open(outname,'wb'));print('total',len(F),file=sys.stderr)
 if sys.argv[1]=='rows':
  for a in rows(read()):print(*a)
