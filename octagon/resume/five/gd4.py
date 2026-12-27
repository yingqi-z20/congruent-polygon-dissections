from math import *
def make():
 for p in [0,1]:
  for u in [1/sqrt(2),.5,.5*(2-sqrt(2)),1,sqrt(2)-1,2-sqrt(2),3-2*sqrt(2),3*sqrt(2)-4,3-sqrt(2),2*sqrt(2)-2,sqrt(2),5-3*sqrt(2)]:
   d=5*u*(1 if not p else 2*cos(pi/8))
   if not 1.3<d<7:continue
   for a in [0,.5,1,2,sqrt(2),sqrt(2)-1,sqrt(2)+1,2-sqrt(2),3-2*sqrt(2),3*sqrt(2)-4,1/sqrt(2),2*sqrt(2)-2,3-sqrt(2),2*sqrt(2)-1,2*sqrt(2)-3,2*sqrt(2)-2.5]:
    if not 0<=a<=d*.8:continue
    yield [4,4,0,1,0,p,3,atan2(1,a)*12/pi,hypot(a,1)/d,round(d,10),round(a,10)]
if __name__=='__main__':
 for x in make():print(*x)
