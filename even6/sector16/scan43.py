from positive import *
from model3 import actions
def candidates(tag,d,total):
 Y=actions(tag,d)
 X=defaultdict(list)
 for s in Y:X[len(s)].append(s)
 for sizes in product(sorted(X),repeat=d):
  if sum(sizes)!=total:continue
  for w in product(*(X[t]for t in sizes)):yield w
def scan(tag,d,total,W,Ms):
 seq=set()
 C=Counter()
 for Z in candidates(tag,d,total):
  R=rows([*Z,*map(other,Z)],W)
  if R in seq:continue
  seq.add(R);C['seen']+=1
  for M in Ms:
   a=sat(R,W,M-2,1000)
   if not a:continue
   C[M]+=1
   b=sat(R,W,M-1,1000)
   if a and b:
    print('SAT',tag,d,total,W,M,Z,len(a),len(b),flush=True)
    import json
    open('positive43.json','w').write(json.dumps([Z,M,a,b]))
    return True
 print('end',tag,W,C,flush=True);return False
if __name__=='__main__':
 for t,W in [('c0',1),('c1',1),('23',2),('24',3)]:
  if scan(t,3,8,W,[4,8,12,16]):break
