from collections import Counter
from itertools import product
# in Z[w], w^2+w+1=0
W=[(1,0),(0,1),(-1,-1)]
def modes(n,show=True):
 for e in product((1,-1),repeat=3):
    if e[1]<e[2]:continue
    sig=(1,1)+e
    pairs=[(i,j,sig[i]*[1,1,-1,1,1][i]*[1,1,-1,1,1][j],([0,0,0,1,2][i]-[0,0,0,1,2][j])%3)
         for i in range(5) for j in range(5) if sig[i]==sig[j]]
    out=[]
    for exp in product(range(n),repeat=3):
        f=(0,1)+exp
        d=[0]*n
        for i,j,s,w in pairs:
            a,b=W[w];d[(f[i]-f[j])%n]+=s*(a+100*b)
        if not any(d):out.append(exp)
    if show:print(n,e,len(out),out[:16])
if __name__=='__main__':
 for n in (7,11,13,17,19):modes(n)
