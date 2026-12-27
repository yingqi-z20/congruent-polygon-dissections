import ctypes as c
from pathlib import Path
prlib=c.CDLL(str(Path('prad.dylib').absolute()))
code=(c.c_int*(8000*60))()
def search(n,a,b,q,d1=1,d2=1,lim=50,nt=4,cap=6,pick=0):
    k=prlib.search_s(n,a,b,c.c_double(q.real),c.c_double(q.imag),d1,d2,code,lim,nt,cap,pick)
    for l in range(k):
       i=l*8000
       d,u,j,z,v=code[i:i+5];i+=5
       sites=[]
       for t in range(z):
          h=code[i];i+=1
          sites.append(code[i:i+h]);i+=h
       yield (j,u,d,1 if pick>0 else -1,v),sites
if __name__=='__main__':
 for a,b,q in [(1,2,.005890416892568395+.05512345953630224j),(1,4,.009883136014252482+.08139494803145823j),(3,4,.0025971971913800363+.021389843275957127j)]:
    print(a,b,[(u,len(w))for u,w in search(13,a,b,q,1,10,180,6)])
