from math import *
import numpy as np
from itertools import combinations_with_replacement
B=np.eye(8,dtype=np.int32)
E=np.stack([2*B[0],*B[1:],B[4]-B[0],B[5]-B[3]-B[1],0*B[0]])
# Phi40 * U^-7 = U^9-U^5+U^1-U^-3+U^-7. add conjugate
E[9]=B[5]-B[1]+B[3]-B[7]
def e(n):
    n=n%40
    if n>20:n=40-n
    return E[n] if n<=10 else -E[20-n]
emb=[j for j in range(20) if gcd(j,40)==1]
M=np.array([[1.0]+[2*cos(i*j*pi/20) for i in range(1,8)] for j in emb])
P=np.array([tan(j*pi/8)/tan(j*pi/40) for j in emb])
C=np.linalg.solve(M,P).round().astype(np.int32)
T=np.array([[(e(i+j)+e(i-j))//(2 if i==0 else 1)//(2 if j==0 else 1) for j in range(8)] for i in range(8)])
def mul(x,y):return np.einsum("...i,...j,ijk->...k",x,y,T)
def sq(x):return mul(x,x)
assert np.max(abs(M@C-P))<1e-6
assert np.max(abs(E@M.T - np.array([[2*cos(i*j*pi/20) for j in emb] for i in range(11)])))<1e-6
def list0(n):
    W=np.stack([i*e(j) for i in (1,-1) for j in range(10)])
    seen={tuple(B[0]*0):0}
    for r in range(1,n+1):
        V=np.array(list(combinations_with_replacement(range(20),r)),np.int32)
        S=W[V].sum(axis=1)
        S=S[(S@M[0]>0)&((S[:,0]+S[:,1]+S[:,4]+S[:,6])%2==0)&((S[:,0]+S[:,2]+S[:,3]+S[:,7])%2==0)]
        for x in map(tuple,S):seen.setdefault(x,r)
    X=np.array(list(seen.keys()),np.int32)
    return X,np.array(list(seen.values())),X@M[0]/2
if __name__=='__main__':
    print('C',C,M@C)
    X,Y,Z=list0(5)
    for i in range(1,6):
        x=X[Y<=i];z=Z[Y<=i]
        print(i,len(z),[(a,b,len(z[(z>a)&(z<b)])) for a,b in [(0,.5),(.3,1.1),(1,1.9),(1.6,2.4),(2.5,3)]])
