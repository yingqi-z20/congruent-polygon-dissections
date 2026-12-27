import ctypes as c
from pathlib import Path
prlib=c.CDLL(str(Path('orbcad.dylib').absolute()))
code=(c.c_int*(8000*60))()
def search(n,a,b,q,d1=1,d2=1,dep=3,lim=3000,nt=6,cap=6,pick=0,seed=1,maxrows=35000):
    k=prlib.search_cad(n,a,b,c.c_double(q.real),c.c_double(q.imag),d1,d2,code,dep,lim,nt,cap,pick,seed,maxrows)
    for l in range(k):
       i=l*8000
       d,u,j,v,z=code[i:i+5];i+=5
       sites=[]
       for t in range(z):
          h=code[i];i+=1
          sites.append(code[i:i+h]);i+=h
       yield (j,u,d,1 if pick>=0 else -1,v),sites
if __name__=='__main__':
 from time import monotonic
 for a,q in [(1,.0005918057303693019+.006386600941900607j),(2,.0018036035896781858+.041009793508927354j)]:
    for dep in [2,3,4,5,6]:
       for d,pick in [(1,0),(2,1),(1,2),(1,-2)]:
           t=monotonic()
           ans=list(search(17,a,4,q,1,d,dep,1000,6,2,pick))
           print(a,dep,d,pick,[(u,len(w))for u,w in ans],round(monotonic()-t,3),flush=True)
           if ans:break
       if ans:break
