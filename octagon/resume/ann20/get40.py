from ring40 import *
import sys
X,Y,Z=list0(int(sys.argv[1]))
V=sq(X)
W=mul(V,C)
for x,y,z,v,w in zip(X,Y,Z,V,W):print(y,z,*x,*v,*w)
