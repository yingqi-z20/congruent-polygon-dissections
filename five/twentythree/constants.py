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
assert H < 1 and C(1) > Q('.99')
assert S(9)**2 + 2*Q('.12')*C(7)*S(9) > 1
assert S(Q(31,32)) > Q('.13')
assert UC(9)<Q('.60')*C(7) and UC(9)<Q('.36')*S(9)
assert 1+Q('.36')**2 < Q('1.07')**2
assert Q('1.07')/1024 < Q('.13')
assert 2*Q('3.14159')/23*S(1)>Q('.037')
assert Q('.28')**2/2 < Q('1.1')*Q('.037')
assert 2*Q('1.07')/(1-Q('1.1')*Q('.04'))<Q('2.25')
assert (Q('.60')+Q('1.07'))/(1-Q('1.1')*Q('.04'))<2
assert Q('1.1')*Q('2.25')+Q('.28')*Q('1.07')<3
assert Q('.28')*Q('1.07') < Q('.30')
assert Q('1.1')/80+Q('.28')*Q('1.07')/(1024*Q('.037')) < Q(1,32)
print("23-gon angular, chord, drift and projection bounds verified")
