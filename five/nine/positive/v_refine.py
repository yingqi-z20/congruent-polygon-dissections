"""Neighbouring points, rotated copies, and further matching constraints.
We re-solve from scratch so that all cells, including unsampled ones, are free.
"""

import json, sys
import numpy as np
from time import monotonic
from multiprocessing import Pool
from cells import seeds, r, w
from match import polygon
from v_test import candidate, qtest, ytest


def around(q, rng, it):
    n = 1000
    edge = r ** rng.integers(0, 9, n) * (1 + (r - 1) * rng.random(n))
    a = seeds(rng, n)
    v = np.r_[
        edge * (1 - 1.0e-7),
        edge * (1 + 1.0e-7),
        a,
        r ** rng.integers(0, 9, n)
        * (1 + (r - 1) * rng.random(n) * min(1, abs(q.t)) * 0.5)
        * (1 - 1.0e-6),
    ]
    return v


def points(q, rng, it):
    v = around(q, rng, it)
    u = q.u
    t = q.t
    offsets = np.r_[
        0.0, u ** rng.integers(0, 9, 2) * np.array([t, t.conjugate()]) * (-1) ** it
    ]
    z = (v[:, None] + offsets).ravel()
    z = z[polygon(z, 0.0)]
    pts = np.concatenate([z, u * z, u * u * z, w * z, w * w * z])
    h = rng.integers(0, 2, len(pts))
    return np.r_[pts, pts.conj()[h > 0]]


def cosets(q, rng):
    t = q.t
    while True:
        for z in around(q, rng, 0).reshape(4, -1).T.ravel():
            for x in (z - t, z * q.u, z / q.u - q.D):
                b = x / q.L
                y = b.imag / w.imag
                x = b.real + y * 0.5
                yield ((x - round(x)) + (y - round(y)) * w) * q.L
            yield ((rng.random() - 0.5) + (rng.random() - 0.5) * w) * q.L


def check_one(row):
    j, k, m = row[:3]
    t0 = monotonic()
    q = candidate(j, k, m)
    rng = np.random.default_rng(33701301 + 921 * j + 17 * k + m)
    fresh = np.random.default_rng(6031179 + 223 * j + 31 * k + m)
    check = None
    try:
        if m:
            for it, z in enumerate(cosets(q, rng), 1):
                q.add(z)
                last = it >= 7500 or q.nv >= 570000
                if last or it in (1, 3, 9, 20, 50, 100, 200) or it % 400 == 0:
                    val = q.solve(6000 if last else 500)
                    if val is False or last:
                        break
            n = q.nv
            h = len(q.table)
            if val:
                model = set(q.sol.get_model())
                d = dict(
                    keys=[np.frombuffer(b, dtype="<i2") for b in q.table],
                    mask=[i in model for i in q.table.values()],
                )
                check = ytest(q, fresh, d, 20)
                if check[0] is None:
                    np.savez_compressed("try-y-%d-%d.npz" % (j, k), **d)
        else:
            for it in range(1, 11):
                val = q.add(points(q, rng, it), 5000 if it == 10 else 500)
                if val is False:
                    break
            n = q.n
            h = len(q.box)
            if val:
                d = dict(
                    keys=np.frombuffer(b"".join(q.box), dtype="<u2").reshape(-1, 9),
                    mask=q.assign[1:],
                )
                check = qtest(q, fresh, d, 16384)
                if check[0][1] == 16384:
                    np.savez_compressed("try-q-%d-%d.npz" % (j, k), **d)
    finally:
        q.sol.delete()
    return [j, k, m, it, n, h, val, check, round(monotonic() - t0, 3)]


if __name__ == "__main__":
    done = set()
    for file in sys.argv[3:]:
        done.update(tuple(a[:3]) for a in map(json.loads, open(file)))
    rows = [
        r
        for r in map(json.loads, open(sys.argv[2]))
        if r[-2] is not False and tuple(r[:3]) not in done
    ]
    rows.sort(key=lambda x: (x[1], 1 - x[2], x[0]))
    with Pool(int(sys.argv[1]), maxtasksperchild=6) as pool:
        for v in pool.imap_unordered(check_one, rows):
            print(json.dumps(v), flush=True)
