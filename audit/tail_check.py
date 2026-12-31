"""Regression test for the geometric tail and the old order threshold.

Uses the released interval geometry, but evaluates the tail independently by
a rational recurrence and charges the first four terms separately. Run with
assertions enabled. A failed window here is a failure of a sufficient test.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parents[1] / "families/扩展/任意两阶"
sys.path.insert(0, str(HERE))
from core import Disk, Rim, I, SCALE, raw
from geometry import Profile
from intervals import check_pi
from midpoints import Tight
from prices import certificate


def rational_tail(v, r):
    # The coefficient 2^(s+2)-1 evolves by x -> 2*x+1, starting at 7.
    assert 0 < r < Q(1, 2)
    w, partial, count = r, Q(0), 7
    for _ in range(4):
        partial += w * count
        count = 2*count + 1
        w *= r
    # S(c) = c + r*S(2c+1). Summing the constant and linear parts
    # from the fifth position yields the exact rational remainder.
    return 16*v*(partial + w*(count + r/(1-r))/(1-2*r))


def independent(base):
    class Alternate(base):
        def __init__(self, d, row):
            super().__init__(d, row)
            exact = rational_tail(Q(self.v.hi, SCALE), Q(self.rho.hi, SCALE))
            upper = -(-exact*SCALE // 1)
            assert self.tail.hi >= upper > 0
            self.tail = raw(upper, upper)
    return Alternate


def run(name, kind, profile, order, expect):
    cursor, scores, failures = 100000, [], []
    for size, lo, hi, rows in json.loads((HERE / name).read_text()):
        assert size == 42500 and cursor == lo < hi
        cursor = hi
        result, _, _ = certificate(kind(100000/I(lo, hi), order), rows,
                                   profile=independent(profile))
        scores.append((result, lo, hi))
        if result >= Q(99, 100):
            failures.append((lo, hi))
    assert cursor == 3200000 and len(failures) == expect, failures
    score, low, high = max(scores)
    print(name, kind.__name__, order, "windows", len(scores), "failed", len(failures),
          "max", f"{float(score):.9f}", "at", low, high, "first failure",
          min(failures, default=None), flush=True)


if __name__ == '__main__':
    check_pi()
    for n in [32768, 42500]:
        run("joint.json", Rim, Tight, n, 16 if n == 32768 else 0)
        run("forward.json", Disk, Profile, n, 13 if n == 32768 else 0)
