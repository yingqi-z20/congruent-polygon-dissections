"""Run with Python 3.10+. No dependencies except the accompanying files."""
import json
from pathlib import Path
from fractions import Fraction
from core import Disk, Rim, I, require
from geometry import SCALE
from intervals import check_pi
from prices import certificate
from midpoints import Tight


def check(file,kind,order,start=100000,end=3200000):
    blocks=json.loads(Path(__file__).with_name(file).read_text())
    cursor=start
    count=events=0
    worst=Fraction(0)
    for n,l,r,rows in blocks:
        require(all(type(i) is int for i in (n,l,r)))
        require(n==42500 and order>=n and cursor==l and l<r<=end)
        cursor=r
        d=kind(100000/I(l,r),order)
        score,q,k=certificate(d,rows,profile=Tight) if file=='joint.json' else certificate(d,rows)
        require(score<Fraction(99,100), (file,n,l,r,score,q))
        count+=len(rows)
        events+=k
        if score>worst:
            worst=score
            where=(l,r,q)
    require(cursor==end)
    print(file,kind.__name__,order,'windows',len(blocks),'profiles',count,'events',events,
          'max',f'{float(worst):.9f}','at',where,flush=True)


if __name__=='__main__':
    check_pi()
    check('joint.json',Rim,42500)
    import sys
    if '--old' in sys.argv:
        check('forward.json',Disk,42500)
        check('forward.json',Rim,56000)
