"""Check constants used in the heptadecagon estimates using rational enclosures."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'oddsmall'))
from verify_constants import check_pi, trig

if not __debug__:
    raise RuntimeError('assertions required')
check_pi()
H = trig(Q(1,17),0)[1]
C = lambda j: trig(Q(j,17),0)[0]
S = lambda j: trig(Q(j,17),1)[0]
assert 2*Q('3.14160')/17 < Q(37,100)
assert 2*S(3) > 1
assert trig(Q(3,17),0)[1] < 2*S(3)
assert C(Q(1,4)) - H > Q(2,128)
assert S(Q(5,8)) > Q(1,128)
assert C(Q(1,3)) - H > 2*Q('1.415')/256
assert Q('1.415')**2 > 2
assert 128*Q('1.415')/(256-Q('1.415')) < C(Q(17,16))
assert (80*C(3)+920*C(Q(1,4))) / 1000 > H
assert 17-Q(23,8) < 15 and 17-Q(23,12) < 16
# Unequal lower bounds at the two X endpoints, then project onto ±3.
assert C(Q(43,10)) > Q(7,10)
assert C(5) > H*Q(61,100)
assert S(4) > S(1)
assert 70*S(1)+61*S(4) > 100*trig(Q(3,17),1)[1]
assert S(Q(31,32)) > Q(176,1000)
assert C(4)*C(6) > trig(Q(7,17),0)[1]
assert S(7)**2 + 2*Q('0.06')*C(4)*S(7) > 1
assert S(Q(1,2)) > Q('0.06')
# Two marks on the same side of the excluded arc.
f = Q(86,100)
assert C(3) > H*f
inner = f*C(6)/trig(Q(7,17),0)[1] - H
assert inner > 0
assert 1-(Q('3.14160')/340)**2/6 > Q(999,1000)
assert (1+2*H*(1-f)/inner) * trig(Q(21,340),1)[1] < 2*Q(999,1000)*S(Q(19,20))
print('17-gon angular, chord, drift and projection bounds verified')
