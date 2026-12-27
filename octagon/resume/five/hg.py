from math import *
import itertools
def groups():
 for m,h,s,k,j in [(6,6,-1,2,0),(12,6,-1,4,-1),(6,3,0,2,0),(6,3,1,2,0),(12,3,1,2,0),(12,3,3,2,0),(12,3,0,4,-1),(12,3,1,4,-1)]:
   for p in (0,1):
      for t in range(24//h):
       for w in range(0,4):
        for r in [.4,.5,.6,.7,.8,.3,.23,.2,.16,.12]:
          yield (m,h,s,k,j,p,t,w,r)
if __name__=='__main__':
 for v in groups():print(*v)
