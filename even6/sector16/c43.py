from quarter import *
from model3 import actions
import first
def U(tag):return actions(tag,1)
first.states=U
def alpha(tag,ratio):
 t=2*ratio
 W={label(s)for s in U(tag)}
 return sorted({q for o,p in {data(x,y)for x,y in product(W,repeat=2)}if o!=p and 0<(q:=F(t-p,o-p))<=F(1,2)})
def cycles(tag,r):
 for f in alpha(tag,r):
  for p,S in scycles(tag,r,f):yield f,p,S
if __name__=='__main__':
 for tag,W in [('c0',1),('c1',1),('23',2),('24',3)]:
  seq=list(cycles(tag,F(4,3)));print(tag,len(seq),Counter(f for f,p,S in seq))
  for j in range(5):
   seq=[(f,p,S)for f,p,S in seq if solve(rows(S,W),W,j)]
   print(j,len(seq),Counter(f for f,p,S in seq),seq[:1])
   if not seq:break
