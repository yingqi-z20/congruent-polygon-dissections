"""Transfer the exact levels in twenty28 to a search instance."""
from math import cos,pi
import sys
from pathlib import Path
u=2*cos(pi/10)
h=(2-u)*(u*u-2)
p=Path(__file__).resolve().parent.parent/'twenty28'/'levels.txt'
with Path(sys.argv[1]+'.txt').open('w')as f:
    print(0,5*h,9*h,14*h,0,5*h,9*h,2,'(1.0,0.0)',file=f)
    for line in p.read_text().splitlines():
        i,a,b,c,d=map(int,line.split())
        print(i,a+b*u+c*(u*u-2)+d*(u**3-3*u),file=f)
