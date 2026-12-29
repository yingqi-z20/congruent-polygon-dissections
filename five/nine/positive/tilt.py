"""Search for the centred threefold prototype with a mirror axis other
than the nine axes of the polygon. Use the exact orbit keys in orbit_h9.
m is the order of u, M the working root of unity order.
"""

from math import gcd, lcm
from multiprocessing import Pool
from random import Random
import sys, json
from orbit_h9 import run


def configs(orders):
    for m in orders:
        assert m % 9 == 0
        M = lcm(m, 36)
        for j in range(1, m // 6 + 1):
            if gcd(j, m // 3) != 1 or 3 * m // gcd(3 * j, m) != m:
                continue
            k = M // m * j
            a = M // 36
            roots = {
                a,
                3 * a,
                (M // 4 - k) % (M // 9),
                (M // 4 - k + M // 18) % (M // 9),
            }
            if m >= 27:
                roots.update({1, M // 9 - 1})
            roots.discard(0)
            roots.discard(M // 18)
            for rot in sorted(roots):
                for d in sorted(
                    set(range(0, M, a)) | {(v + k) % M for v in range(0, M, a)}
                ):
                    # For odd m the working roots of unity in Q(zeta_m) have order 2m.
                    base = M // lcm(2, m)
                    if (d - rot) % base or 2 * d % base:
                        continue
                    if d % (M // 2) == 0:
                        continue
                    for n in [2.5, 3.5, 5, 7, 10, 15, 30, 60]:
                        yield (M, k, 3, d, n, 0, rot)


def test(args):
    p, lim, cap, dep, count = args
    order = [0, 9, 18, 19, 20, 21, 22, 23] + list(range(24, 24 + count))
    out = []
    for j in order[:count]:
        row = run(p, j, lim, cap, dep)
        out.append(row)
        if row[5] is False:
            break
    return out


if __name__ == "__main__":
    workers, limit, cap, dep, count, num = map(int, sys.argv[1:7])
    if sys.argv[7].endswith(".jsonl"):
        L = [
            tuple(a[0][0])
            for a in map(json.loads, open(sys.argv[7]))
            if a[-1][5] is not False
        ]
    else:
        L = list(dict.fromkeys(configs(map(int, sys.argv[7:]))))
    Random(713574).shuffle(L)
    with Pool(workers, maxtasksperchild=50) as pool:
        for row in pool.imap_unordered(
            test, ((p, limit, cap, dep, count) for p in L[: num or None])
        ):
            print(json.dumps(row), flush=True)
