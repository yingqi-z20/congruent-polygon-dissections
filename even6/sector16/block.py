from low import rank
from itertools import combinations,product
from collections import Counter
def types(m,l):
 for j in range(2 if m==3 else 1):
  W=[(j,0),(j,3),(1-j,2)] if m==3 else [(0,0),(1,0),(0,1),(1,1)]
  for neg in combinations(range(m),m-l):
   A=[[[0]*4 for i in range(2)]for k in range(2)]
   for i,(k,s) in enumerate(W):
    for sign,tau in product((0,1),repeat=2):
     A[sign^k][int(tau!=(i in neg))][tau+2*sign]+=2**(3-s if sign else s)
   yield A
def block(seq):
 W=[list(types(*q))for q in seq]
 for V in product(*W):
  M=[[x+y for x,y in zip(X[k][0],Y[k][1])]+[1] for X,Y in zip(V,V[1:])for k in (0,1)]
  yield rank(M)
if __name__=='__main__':
 seq=[(4,2),(3,0),(3,1),(3,2),(3,3)]
 for k in range(5):
  print(k,Counter(block((seq*2)[k:k+6])))
