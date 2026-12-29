"""Candidate search informed by the two-character restriction.
The two searches share parameters but choose different unknowns.
"""

import json
from multiprocessing import Pool
from time import monotonic
import sys
import numpy as np
from directions import gen
from critical import cosets
from match import Candidate
from cells import Trial, seeds, w, r, normal, apothem


def line_levels(p, a, kind):
    t = a.t
    # Candidate support lines through the vertices translated by
    # shortest lattice directions and whole-period displacements.
    b = np.array(
        [
            t,
            t.conjugate(),
            t - t.conjugate(),
            (1 - w) * (t - t.conjugate()),
            t * (r - 1),
            t * (r + 1),
            t * (w - 1),
        ]
    )
    if kind == 16:
        v = np.r_[(np.inner(b[:, None], normal[:, None])).real.ravel(), 0.0]
        d = np.add.outer(v[:18], v[18:36]).ravel()
        m = np.r_[v, d, -v, -d, apothem, np.arange(1, 11) * 0.1]
    elif kind == 17:
        v = t - t.conjugate()
        z = abs(v) * np.sin(2 * np.pi * np.arange(1, 4) / 9)
        steps = np.mgrid[-2:3, -2:3, -2:3].reshape(3, -1)
        m = np.r_[z @ steps, apothem, (np.arange(-6, 7)[:, None] * z).ravel()]
    elif kind == 18:
        v = t / (r + 1)
        z = np.r_[v * normal, 0.0, t * normal, (t - t.conjugate()) * normal].real
        m = np.r_[
            np.add.outer(z, z).ravel(), np.subtract.outer(z, z).ravel(), 0.0, apothem
        ]
    else:
        raise ValueError(kind)
    d = np.sort(m[(m >= -1.0e-8) & (m < 2.01)])
    return d[np.r_[True, np.diff(d) > 1.0e-8]]


def one(item):
    j, k, mode, params = item
    p, tag, scale = params
    t0 = monotonic()
    q = Candidate(p, 0 if k >= 16 else k) if mode else Trial(p, 0 if k >= 16 else k)
    rng = np.random.default_rng(13902301 + j * 37 + k)
    if k >= 16:
        q.cell = q.levels = line_levels(p, q, k)
    try:
        if mode:
            pos = cosets(q, rng)
            for step, z in enumerate(pos, 1):
                q.add(z)
                last = q.nv >= 180000 or step >= 2200
                if last or step in (1, 3, 6, 15, 36, 90, 180) or step % 300 == 0:
                    val = q.solve(1000 if last else 160)
                    if val is False or last:
                        break
            n = q.nv
            if val is True:
                q.save("mat-%d-%d.npz" % (j, k))
        else:
            for step, count in enumerate(
                (500, 2000, 8000, 32000, 65000, 65000, 65000, 65000), 1
            ):
                x = seeds(rng, count)
                n0 = max(24, count // 16)
                e = r ** rng.integers(0, 9, n0) * (1.0 + (r - 1) * rng.random(n0))
                e = np.r_[e * (1 + 1.0e-7), e * (1 - 1.0e-7)] * q.u + q.t
                sub = e[np.max((e[:, None] * normal).real, axis=1) < apothem]
                val = q.add(np.r_[x, sub], 400)
                if val is False:
                    break
            n = q.n
            if val is True:
                np.savez_compressed(
                    "cell-%d-%d.npz" % (j, k),
                    keys=np.frombuffer(b"".join(q.box), dtype="<u2").reshape(-1, 9),
                    mask=q.assign[1:],
                    levels=q.levels,
                )
        return [j, k, mode, step, n, val, round(monotonic() - t0, 4)]
    finally:
        q.sol.delete()


if __name__ == "__main__":
    procs, bound, depth = map(int, sys.argv[1:4])
    data = gen(bound, depth)
    work = [
        (j, int(arg) % 100, int(arg) // 100, p)
        for arg in sys.argv[4:]
        for j, p in enumerate(data)
    ]
    with Pool(procs, maxtasksperchild=15) as pool:
        for row in pool.imap_unordered(one, work):
            print(json.dumps(row), flush=True)
