"""Try tilted threefold placements satisfying the necessary endpoint and
signed-length constraints (U3) at orders 27 and 36. The order-27 samples
have negative reflection phase relative to mu_27. Exact orbit names and
floating polygon tests as in tilt.py. These are searches, not proofs.
"""

from math import cos, pi
from random import Random
from multiprocessing import Pool
import sys, json
from tilt import test


def configs():
    v = 1 + 2 * cos(pi / 9)
    for m, ks, ts in [(108, [4, 8, 16], range(1, 12, 2)), (36, [1, 5], [1, 3])]:
        for k in ks:
            for t in ts:
                if m == 108:
                    assert (m // 2 - 2 * t) % 4 == 0
                    n0 = 3 if (m // 2 - 2 * t - 2 * k) % (m // 9) == 0 else 6
                else:
                    assert (2 * t + 2 * k) % (m // 9) == 0
                    n0 = 9
                for d in range(t % 2 if m == 108 else 0, m, 2 if m == 108 else 1):
                    if not d % (m // 2):
                        continue
                    for j in range(4):
                        for a in [1, 2, 3, 4, 5, 7, 9, 13, 17, 23, 31, 43, 59]:
                            n = n0 * a / v**j
                            if 2.15 < n < 22:
                                yield (m, k, 3, d, n, 0, t), (n0, a, j)


if __name__ == "__main__":
    workers, limit, cap, dep, count, num = map(int, sys.argv[1:7])
    if len(sys.argv) > 7:
        L = [
            (tuple(row[0][0]), tag)
            for tag, row in map(json.loads, open(sys.argv[7]))
            if row[-1][5] is not False
        ]
    else:
        L = list(configs())
    tags = dict(L)
    assert len(tags) == len(L)
    print("choices", len(L), file=sys.stderr, flush=True)
    Random(831719).shuffle(L)
    with Pool(workers, maxtasksperchild=50) as pool:
        for row in pool.imap_unordered(
            test, ((p, limit, cap, dep, count) for p, tag in L[: num or None])
        ):
            print(json.dumps((tags[tuple(row[0][0])], row)), flush=True)
