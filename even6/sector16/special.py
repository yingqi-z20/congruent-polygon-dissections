from local import *
G2=list(graphs(5,16))[2]
def special(G):
 a,A,M=G
 opt=[]
 for i in range(5):
  L=A[i][0];R=A[i-1][1]
  w=[]
  for j in (0,1) if M[i]==3 else (0,):
   D=[(i+5*j,0),(i+5*j,3),(i+5*(1-j),2)] if M[i]==3 else [(i,0),(i+5,0),(i,1),(i+5,1)]
   for a in combinations(range(M[i]),R):
    w.append(tuple((r,int(k in a),s) for k,(r,s) in enumerate(D)))
  opt.append(w)
 for p in product(*opt):yield sum(p,())
exec(open('local.py').read().split("if __name__")[0].replace('def local','def small').replace('assert k in (0,2)','').replace('h=(k//2)^sigma','h=k if sigma==0 else 3-k'))
if __name__=='__main__':
 V=list(special(G2));print(len(V))
 for k in range(5):
  V=[v for v in V if small(v,k)]
  print(k,len(V),V[:1])
  if not V:break
