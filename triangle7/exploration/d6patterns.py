from itertools import combinations_with_replacement as comb, product
from collections import Counter, defaultdict
from functools import lru_cache
P=((0,1,2),(1,2,0),(2,0,1),(0,2,1),(2,1,0),(1,0,2))
R=range(6)
G=range(12)
def cmp(i,j):
 return P.index(tuple(P[j%6][h] for h in P[i%6]))+6*((i//6)^(j//6))
def canon(p):
 return min(tuple(sorted(cmp(cmp(a,k),b) for k in p)) for a in R for b in G)
def signed(n):
 return -1 if n>=6 else 1
def tally(p):
 a=sum(-1 if i%6>=3 else 1 for i in p)
 b=sum(signed(i) for i in p)
 c=sum(signed(i)*(-1 if i%6>=3 else 1) for i in p)
 def W(n):return sum(x*x for x in n)-sum(x*y for i,x in enumerate(n) for y in n[i+1:])
 def F(s):
  N=[p.count(i)+s*p.count(6+i) for i in R]
  return W(N[:3])-W(N[3:])
 return a,b,c,F(1),F(-1)
def unique(p):
 return tuple(sorted(set(p)))
def types():
 Q=set()
 for p in comb(G,7):
  a,b,c,A,B=tally(p)
  if abs(a)==7 or abs(b)==7 or A*B:continue
  Q.add(canon(p))
 return sorted(Q)
def direct(p):
 N={}
 for q in (p,tuple(sorted(cmp(i,6) for i in p))):
  for s in product([i for i in unique(q) if i<6],repeat=3):
   if any(q.count(i)<s.count(i) for i in s):continue
   h=tuple(P[g][k] for k,g in enumerate(s))
   N[q,s]=h
 return N
def mixed(p):
 N={}
 for a in range(3):
  H=[tuple(i for i in unique(p) if P[i%6][k]==a) for k in range(3)]
  for s in product(*H):
   if min(s)>=6 or max(s)<6:continue
   N[p,s]=a
 return N
def cornercanon(seq):
 def orbit():
  for a in R:
   q=tuple(cmp(a,seq[P[a][i]]) for i in range(3))+tuple(cmp(a,k) for k in seq[3:])
   for b in R:
    r=tuple(cmp(k,b) for k in q)
    yield r[:3]+tuple(sorted(r[3:]))
 return min(orbit())

def gather():
 S=set()
 for p in types():
  for q,s in (*direct(p),*mixed(p)):
   r=list(q)
   for a in s:r.remove(a)
   u=s+tuple(r)
   if sum(a<6 for a in s)<2:u=tuple((a+6)%12 for a in u)
   S.add(cornercanon(u))
 return sorted(S)
def classify(p):
 b=sum(g>=6 for g in p[:3])
 j={P[g%6][i] for i,g in enumerate(p[:3])}
 return 0 if b else len(j)
def enc(p):return ''.join('0123456789AB'[i] for i in p)
def dec(p):return tuple(int(x,16) for x in p.strip())
