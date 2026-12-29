"""Check constants used in the regular 19-gon estimates using rational enclosures."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'oddsmall'))
from verify_constants import check_pi, trig

if not __debug__:
    raise RuntimeError('assertions required')
check_pi()
H = trig(Q(1,19),0)[1]
C = lambda j: trig(Q(j,19),0)[0]
S = lambda j: trig(Q(j,19),1)[0]
assert 2*Q('3.14160')/19 < Q(34,100)
assert 2*S(4) > 1
assert trig(Q(3,19),0)[1] < 2*S(3)
assert C(Q(1,4)) - H > Q(2,160)
assert S(Q(5,8)) > Q(1,160)
assert S(Q(31,32)) > Q(158,1000)
assert C(Q(1,3)) - H > 2*Q('1.415')/256
assert Q('1.415')**2 > 2
assert 160*Q('1.415')/(256-Q('1.415')) < C(Q(17,16))
UC = lambda j: trig(Q(j,19),0)[1]
assert C(4)*C(7) > UC(8)
assert S(8)**2 + 2*Q('.06')*C(4)*S(8) > 1
assert S(Q(3,4)) > Q('.06')
assert UC(8) < Q('.32')*C(4)
assert UC(8) < Q('.26')*S(8)
assert 1+Q('.26')**2 < Q('1.04')**2
assert 2*Q('3.14159')/19*S(1) > Q('.054')
assert Q('.34')**2/2 < Q('1.1')*Q('.054')
assert 2*Q('1.04')/(1-Q('1.1')*Q('.04')) < Q('2.2')
assert Q('1.1')*Q('2.2')+Q('.34')*Q('1.04') < 3
assert (Q('.32')+Q('1.04'))/(1-Q('1.1')*Q('.04')) < 2
assert (80*C(3)+920*C(Q(1,4))) / 1000 > H
assert 19-Q(23,8) < 17 and 19-Q(23,12) < 18
print("19-gon angular, chord, drift and projection bounds verified")
