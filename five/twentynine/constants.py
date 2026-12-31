"""Rational checks for the changed 29-gon constants, in units of pi / 29."""

from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "oddsmall"))
from verify_constants import check_pi, trig

if not __debug__:
    raise RuntimeError("assertions required")
check_pi()
C = lambda j: trig(Q(j, 29), 0)[0]
S = lambda j: trig(Q(j, 29), 1)[0]
U = lambda j: trig(Q(j, 29), 0)[1]
H = U(1)
assert 2 * Q("3.14160") / 29 < Q(".22")
assert 2 * S(5) > 1 and U(5) < 2 * S(5)
assert C(Q(1, 4)) - H > Q(2, 384)
assert S(12) > Q(".96")
assert C(Q(1, 4)) - H > 2 / (384 * S(12))
assert 1 / C(Q(1, 4)) - 1 < Q(1, 2000)
assert S(Q(1, 8)) > Q(1, 384)
assert S(Q(5, 8)) > Q(1, 384)
assert C(Q(1, 3)) - H > 2 * Q("1.415") / 640
assert Q("1.415") ** 2 > 2
assert 384 * Q("1.415") / (640 - Q("1.415")) < C(Q(17, 16))
assert 384 * Q("1.415") / (640 - Q("1.415")) < C(Q(9, 2))
assert (80 * C(3) + 920 * C(Q(1, 4))) / 1000 > H
assert 29 - Q(23, 8) < 27 and 29 - Q(23, 4) < 24
assert H < 1 and C(1) > Q(".99413")
# Small-translation charts. Check the uniform projection remainders
# and the step-count cone at (A,B)=(1,16).
assert U(13) / C(7) < Q(1, 4)
assert U(13) / S(13) < Q(1, 6)
assert Q("1.02") ** 2 > 1 + Q(1, 36)
assert S(Q(31, 32)) > Q("1.02") / 1024
assert 2 * Q("3.14159") * S(1) / 29 > Q(".023")
assert Q(".22") ** 2 / 2 < Q("1.1") * Q(".023")
assert 2 * Q("1.02") / (1 - Q("1.1") / 32) < Q("2.25")
assert Q("1.1") * Q("2.25") + Q(".22") * Q("1.02") < 3
assert Q("1.1") / 80 + Q(".22") * Q("1.02") / (1024 * Q(".023")) < Q(1, 32)
assert (Q(1, 4) + Q("1.02")) / (1 - Q("1.1") / 32) < 2
for m in range(30):
    for n in range(30 - m):
        if m + n and (m - 16 * n) in (0, -29, -58, -87):
            assert 3 * n <= 2 * m <= 32 * n
print("29-gon angular, chord, center and drift bounds verified")
