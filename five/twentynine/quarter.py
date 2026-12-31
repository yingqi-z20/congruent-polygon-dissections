"""Rational checker for quarter-step directions around the half-step branch."""

from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from math import floor, ceil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "oddsmall"))
from verify_constants import alternating, check_pi

if not __debug__:
    raise RuntimeError("need assertions")
D = 1 << 56
F = 1 << 20
ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "复核记录" / "二十九边形" / "四分步权重.txt"


def down(x):
    return Q(floor(D * x), D)


def up(x):
    return Q(ceil(D * x), D)


@lru_cache(None)
def cosine(j):
    """cos(pi*j/58)."""
    j %= 116
    j = min(j, 116 - j)
    if j > 29:
        l, r = cosine(58 - j)
        return -r, -l
    if j == 29:
        return Q(0), Q(0)
    a = Q(j, 58)
    l = alternating(Q("3.141592653589794") * a, 0, 24)[0]
    r = alternating(Q("3.141592653589793") * a, 0, 24)[1]
    return down(l), up(r)


@lru_cache(None)
def exp_bounds(x):
    a = x / 64
    assert abs(a) <= Q(1, 2)
    s = t = Q(1)
    for k in range(1, 13):
        t *= a / k
        s += t
    err = 2 * abs(t * a / 13)
    l, r = down(s - err), up(s + err)
    assert l > 0
    for _ in range(6):
        l, r = down(l * l), up(r * r)
    return l, r


def span(a, b):
    c = [i * j for i in a for j in b]
    return min(c), max(c)


def audit(row):
    assert len(row) == 7 + 58
    a, b, t, c, u, v = (Q(i, F) for i in row[:6])
    T = Q(row[6], 4)
    assert 0 < T <= 20 and min(a, b, t, c) >= 0 and u <= v
    weights = [Q(k, 10**8) for k in row[7:]]
    cs = [cosine(2 * j + 1) for j in range(58)]
    extra = Q(0)
    right = [Q(0), Q(0)]
    for j, w in enumerate(weights):
        l, r = cs[j]
        right[0] += w
        right[1] += w * (
            exp_bounds(-T * c * l)[1] if w > 0 else exp_bounds(-T * c * r)[0]
        )
        if w < 0:
            g = max(1, exp_bounds(-T * c * l)[1])
            extra += -w * g * (T * c * max(abs(l), abs(r))) ** 2 / 8
    for k in range(58):
        q = (k + 13) % 58
        js = ((k + 4) % 58, (k - 28) % 58, 57 - k, q, 57 - q)
        angle = 2 * q + 1 - 30
        x0, x1 = cosine(angle)
        y0, y1 = span(cosine(29 - angle), (u, v))
        z0, z1 = span(cs[q], (0, c))
        lo, hi = x0 + y0 - z1, x1 + y1 - z0
        ref = (lo + hi) / 2 > 0
        mid = (lo + hi) / 2 if ref else Q(0)
        err = (a + t, b + t, t, 0, 0) if ref else (a, b, 0, t, t)
        # x >= 1/10, |W| <= 1
        assert exp_bounds(T * (c + mid - (lo if ref else 0)))[1] < 2
        col = Q(0)
        for i, j in enumerate(js):
            e = Q(217, 100) * err[i]
            w = weights[j]
            if w >= 0:
                col += w * exp_bounds(T * ((lo if i >= 3 else 0) - mid - e))[0]
            else:
                col += w * exp_bounds(T * ((hi if i >= 3 else 0) - mid + e))[1]
        extra += 2 * max(0, -col)
    gap = floor((1 << 48) * (-max(right) - extra))
    assert gap > 0
    return gap


def generate(dest=None):
    check_pi()
    assert 2 * Q("3.14160") / 29 < Q(217, 1000)
    rows = [
        list(map(int, line.split())) for line in SOURCE.read_text("ascii").splitlines()
    ]
    gaps = list(map(audit, rows))
    print(
        "quarter-step records",
        len(gaps),
        "columns",
        len(gaps) * 58,
        "minimum gap (1/2^48)",
        min(gaps),
    )
    if dest:
        with (dest / "quarter.inc").open("w") as f:
            for row in rows:
                print("{" + ",".join(map(str, row[:6])) + "},", file=f)


if __name__ == "__main__":
    generate()
