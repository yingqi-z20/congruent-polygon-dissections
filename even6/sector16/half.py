import sys
sys.path.insert(0,'../sector')
from verify import *
def extras(tag):
 if tag=='F':
  for left,right,third in product(BITS,repeat=3):
   yield ((1-left,2*left),(right,2*right),(third,1))
 elif tag=='G':
  for j in BITS:yield ((j,0),(j,3),(j,1))
 elif tag=='H':
  for j in BITS:yield ((j,0),(j,3),(1-j,2))
def states2(tag):
 if tag in 'AB':yield from states(tag,1);return
 for pat in extras(tag):
  for E in product(BITS,repeat=3):yield tuple((*p,e) for p,e in zip(pat,E))
def pars(areas):
 ans=set()
 for a,b in areas:
  if a==b:continue
  f=Fraction(3-b,a-b)
  if 0<=f<=Fraction(1,2):ans.add(f)
 return sorted(ans)+[None]
def swap(X):return tuple(sorted((j^1,h,e)for j,h,e in X))
def graph(tag,w):
 S=sorted(set(tuple(sorted(s))for s in states2(tag)))
 reps=[i for i,x in enumerate(S)if x<=swap(x)]
 flip={i:S.index(swap(x)) for i,x in enumerate(S)}
 edges={};stats=Counter()
 for i in reps:
  for j,y in enumerate(S):
   x=S[i]; a,b=area_pair(x,y)
   if (a==b and a!=3) or (a!=b and not 0<=Fraction(3-b,a-b)<=Fraction(1,2)):continue
   stats['all']+=1
   R=frozenset(row(x,y,w,t,f)for t,f in product(BITS,repeat=2))
   if not origin(R):continue
   stats['o']+=1
   if not corner(R,w):continue
   stats['c']+=1
   eq=tuple(augmented(e)for e in sorted(R))
   edges[i,j]=(a,b,R,eq)
 print(tag,w,len(S),len(reps),stats)
 for alpha in pars({(a,b)for a,b,R,eq in edges.values()}):
  G=defaultdict(list)
  for (i,j),(a,b,R,eq) in edges.items():
   if a==b or (alpha is not None and b+alpha*(a-b)==3):
    G[i].append((min(j,flip[j]),j,R,eq))
  print('alpha',alpha,'edges',sum(map(len,G.values())))
  yield S,reps,flip,alpha,G

if __name__=='__main__':
 for tag,w in [('A',1),('B',1),('F',2),('G',3),('H',3)]:list(graph(tag,w))
@lru_cache(None)
def checkeq(R,w):
 return origin(R) and corner(R,w)
def paths(S,reps,flip,alpha,G,w,lim=100000,use_test=True):
 cnt=Counter();found=defaultdict(dict)
 for start in reps:
  def walk(path,T,basis,R,par):
   for z,j,eq,v in G[path[-1]]:
    if z<start or (z!=start and z in path): continue
    a=extend(basis,v)
    if a is None:continue
    step=par^(z!=j)
    U=R|eq
    if use_test and not checkeq(U,w):continue
    cnt[len(path),z==start]+=1
    if sum(cnt.values())>lim:raise TimeoutError
    if z==start:
     key=(len(path)%2,step)
     if U not in found[key]:found[key][U]=(path,T+[j])
    else:walk(path+[z],T+[j],a,U,step)
  try:walk([start],[],(),frozenset(),0)
  except TimeoutError:
   print('TIME',start);break
 print('stats',dict(cnt),{k:len(v)for k,v in found.items()},flush=True)
 return found
