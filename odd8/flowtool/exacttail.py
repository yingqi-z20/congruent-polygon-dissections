"""Solve a small remaining integer system of polygon endpoint conditions."""
from flint import fmpz_mat
import numpy as np, sys
from math import lcm
name=sys.argv[1]
A=np.loadtxt(name,dtype=np.int64,ndmin=2)
rref,_,r=fmpz_mat(A[:,:-1].T.tolist()).rref()
I=[next(j for j,x in enumerate(row)if x)for row in rref.tolist()[:r]]
a=A[I,:-1]
b=fmpz_mat(A[I,-1:].tolist())
rng=np.random.default_rng(2028)
n=a.shape[1];best=None
for t in range(50):
 k=min(n,max(6*r,20))
 J=rng.choice(n,k,replace=False)
 H,T=fmpz_mat(a[:,J].T.tolist()).hnf(transform=True)
 h=fmpz_mat(H.tolist()[:r]).transpose()
 if not h.det():continue
 x=h.solve(b)
 fac=lcm(*(int(w.denominator)for w in x.entries()))
 X=fmpz_mat([[int(w*fac) for w in x.entries()]])
 y=X*fmpz_mat(T.tolist()[:r])
 if k>r:
  G=fmpz_mat(T.tolist()[r:]).lll()
  z=(G*G.transpose()).solve(G*y.transpose())
  Y=fmpz_mat([[(2*int(w.numerator)+int(w.denominator))//(2*int(w.denominator)) for w in z.entries()]])
  y-=Y*G
 v=np.zeros(n,dtype=object);v[J]=[int(w)for w in y.entries()]
 assert np.all((A[:,:-1].astype(object)@v)==fac*A[:,-1].astype(object))
 key=fac,max(abs(v)),sum(abs(v))
 if best is None or key<best:
  best=key; print('rank',r,'best',best)
  with open(name+'.sol','w')as f: print(fac,*v,file=f)
 if best[0]==1 and best[1]<4:break
