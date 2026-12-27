import numpy as np,sys,gzip
name,source=sys.argv[1:3]
x=np.loadtxt(source,dtype=np.int64)
B=x[0];x[0]=0
m,n=np.fromfile(name+'.raw',np.int32,count=2)
assert len(x)==n+1
e=np.memmap(name+'.raw',dtype=np.int32,mode='r',offset=8).reshape(-1,3)
assert np.all(e[:,2]==1)
starts=np.cumsum(np.bincount(e[:,0]))
assert len(starts)==m and starts[-1]==len(e)
z=np.add.reduceat(x[e[:,1]],np.r_[0,starts[:-1]])
assert np.all(z==B)
print('raw rows',m,n,'range',min(x[1:]),max(x[1:]),'bad',np.count_nonzero(x[1:]<=0),np.count_nonzero(x>=B))
assert x[1:].min()>0 and x.max()<B
raw=np.fromfile(name+'.var',np.int32)
I=raw[:5];A=raw[5:].reshape(-1,8)
assert len(A)==sum(I) and A.max()==n
W=x[A]
assert np.all(W.sum(axis=1)==B)
print('size',len(A),I,len(x)-1,np.count_nonzero(A))
with gzip.open(name+'.weights.txt.gz','wt',encoding='ascii',compresslevel=6)as out:
 print(B,file=out)
 np.savetxt(out,W,fmt='%i')
