from math import *
import subprocess,sys
from gd4 import make
def jobs():
 for v in make():
  m,h,s,k,g,p,t,w,r,d,a=v
  d=round(d,10);a=round(a,10)
  if p or d>4.3 or a in [0,1] or a>1.6:continue
  if abs(a*sqrt(2)-1)<1e-6 or abs(a-.5)<1e-6:
   f=32
  else:f=0
  for dep,dep2 in [(2,2),(3,3),(4,4),(5,5),(3,6),(6,6),(7,7)]:
   if f and dep>4:continue
   yield d,a,dep,dep2,f
if __name__=='__main__':
 for i,(d,a,h,k,f) in enumerate(jobs()):
  q=subprocess.check_output(['./d4',str(d),str(a),str(h),str(k),str(f),'4500',f'od4.{i}']).decode()
  print(q.strip(),flush=True)
  if q.split()[-2]=='10':break
