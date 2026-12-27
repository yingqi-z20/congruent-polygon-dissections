from first import *
def actions(tag,S):
 if tag!='c0':return states(tag)
 out=[]
 for a,b in product((0,1),repeat=2):
  for l in range(5):
   for X in combinations(range(4),l):
    out.append([(0,0,a),(1,0,b)]+[(k//2,1,k%2)for k in X])
 return out
def other(s):return [(j^1,k,h)for j,k,h in s]
def check(tag,d,M):
 W=actions(tag,d)
 reps=0
 for cells in product(W,repeat=d):
  if sum(map(len,cells))!=3*d:continue
  reps+=1
  seq=[*cells,*[other(s)for s in cells]]
  a=test(seq,M-2,True)
  if not a:continue
  b=test(seq,M-1,True)
  if not b:continue
  print('SAT',tag,d,M,cells,a,b,flush=True);return True
 print('NO',tag,d,M,reps,flush=True)
if __name__=='__main__':
 for M in (3,6):
  for tag in ['c1','c0']:
   if check(tag,2,M):break
