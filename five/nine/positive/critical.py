"""Refine 3+2 search proposals at translated supporting lines."""

from match import Candidate, params0, w
from cells import r
from multiprocessing import Pool
import numpy as np
import json, sys, time


def cosets(a, rng):
    j = 0
    while 1:
        i = (j * 5) % 9
        k = j % 3
        # One crossing is the original boundary, another a translated one.
        v = r**i * (1 + (r - 1) * (rng.random() * 0.99999999 + 5.0e-9))
        s = j % 6

        def z(x):
            p = x - a.c
            if s in (0, 1, 3, 5):
                return (p - a.t) * w**k
            if s == 2:
                return p * a.u
            return p / a.u - a.D

        for sign in [-1, 1]:
            q = z(v * (1 + sign * 1.0e-7)) / a.L
            y = q.imag / w.imag
            x = q.real + 0.5 * y
            yield ((x - round(x)) + (y - round(y)) * w) * a.L
        yield ((rng.random() - 0.5) + (rng.random() - 0.5) * w) * a.L
        j += 1


def search(it):
    i, k = it
    p = params0[i]
    ti = time.monotonic()
    a = Candidate(p, k)
    rng = np.random.default_rng(992371 + i)
    try:
        for j, z in enumerate(cosets(a, rng), 1):
            a.add(z)
            last = j >= 12000 or a.nv >= 320000
            if last or j == 3 or j == 18 or j == 45 or j % 150 == 0:
                v = a.solve(1200 if not last else 10000)
                if v is False or last:
                    break
        row = [i, k, j, a.nv, len(a.table), v, round(time.monotonic() - ti, 2)]
        if v:
            name = "crit-%d-%d-%d.npz" % (i, k, j)
            a.save(name)
            row.append(name)
        return row
    finally:
        a.sol.delete()


if __name__ == "__main__":
    work = [
        (d["i"], d["k"])
        for d in map(json.loads, open(sys.argv[2]))
        if d["status"] == True or d["status"] is None
    ]
    with Pool(int(sys.argv[1]), maxtasksperchild=5) as pool:
        for r0 in pool.imap_unordered(search, work):
            print(json.dumps(r0), flush=True)
