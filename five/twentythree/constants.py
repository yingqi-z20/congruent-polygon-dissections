"""Exact trigonometric checks for the 23-gon mixed sweep."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'oddsmall'))
from verify_constants import check_pi, trig

if not __debug__:
    raise RuntimeError('assertions required')
check_pi()
C = lambda j: trig(Q(j,23),0)[0]
S = lambda j: trig(Q(j,23),1)[0]
UC = lambda j: trig(Q(j,23),0)[1]
H = UC(1)
assert 2*Q('3.14160')/23 < Q(28,100)
assert 2*S(4) > 1 and UC(4) < 2*S(4)
assert C(Q(1,4)) - H > Q(2,240)
assert S(Q(5,8)) > Q(1,240)
assert C(Q(1,3)) - H > 2*Q('1.415')/384
assert Q('1.415')**2 > 2
assert 240*Q('1.415')/(384-Q('1.415')) < C(Q(17,16))
assert (80*C(3)+920*C(Q(1,4))) / 1000 > H
assert 23-Q(23,8) < 21 and 23-Q(23,12) < 22
print("23-gon angular, chord, drift and projection bounds verified")
