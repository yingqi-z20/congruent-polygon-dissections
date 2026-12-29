"""Order 36, centred mirror and 3+2 incidence test.
The imaginary parts are generated arithmetically. Solve simultaneously on
families of displaced complete lattice cosets, with one symmetric Y.
Floating proposals only.
"""

from math import pi, cos, sin, atan2, tan, sqrt
from multiprocessing import Pool
from time import monotonic
import json, sys
import numpy as np
from match import Candidate, H, polygon, w, normal
from critical import cosets


def choices():
    b = 2 * cos(pi / 9)
    c = 2 * cos(2 * pi / 9)
    d = 2 * cos(pi / 18)
    ref = sin(pi / 9) / sqrt(3)
    N = [
        1,
        2,
        b,
        c,
        d,
        1 / b,
        1 / c,
        1 / d,
        b - 1,
        c - 1,
        1 / (b - 1),
        1 / (c - 1),
        b / c,
        c / b,
        d / b,
        d / c,
        2 / b,
        2 / c,
        2 / d,
        b * c,
    ]
    slopes = [
        0,
        tan(pi / 18),
        -tan(pi / 18),
        tan(pi / 9),
        -tan(pi / 9),
        sin(pi / 9) / sqrt(3),
        -sin(pi / 9) / sqrt(3),
        tan(pi / 36),
        -tan(pi / 36),
        0.2,
        -0.2,
        0.3,
        -0.3,
        0.1,
        -0.1,
    ]
    for a in (10, 50):
        for k, h in enumerate(N):
            for sign in (-1, 1):
                y = ref / h * sign
                if not 0.069 <= abs(y) <= 0.385:
                    continue
                for j, q in enumerate(slopes):
                    x = q * y
                    if a == 10:
                        if y > 0 and not (-0.38 <= q <= 0 or q > 0.22):
                            continue
                        if y < 0 and q < -0.14:
                            continue
                    if a == 50 and q < -0.17:
                        continue
                    yield a, k, sign, j, x, y


def levels(q, k):
    u = q.u
    # Candidate supporting lines arise from each of the two angle classes of P.
    t = q.t
    L = [
        0,
        t,
        t.conjugate(),
        t - t.conjugate(),
        (1 - w) * (t - t.conjugate()),
        (1 - w) * t,
    ]
    if k == 1:
        B = np.r_[
            normal * t, normal * t.conjugate(), normal * q.D, normal * q.L, 0.0
        ].real
    elif k == 2:
        B = (normal[:, None] * np.array(L)).real.ravel()
        B = np.r_[np.add.outer(B[:18], B[18:]).ravel(), B]
    else:
        B = np.r_[0.0, (normal[:, None] * np.r_[t, u * t, q.D, u * q.D]).real.ravel()]
        A = np.unique(np.round(np.r_[B, -B], 10))
        if k == 3:
            B = np.r_[np.add.outer(A, A).ravel(), B]
        if k == 4:
            A = np.unique(np.round(np.r_[0.0, normal * q.D, normal * q.D * u].real, 10))
            B = np.r_[B, np.add.outer(A, A).ravel(), np.subtract.outer(A, A).ravel()]
    L = np.r_[B, -B, H, H - B, H + B, 2 * H - B, 2 * H + B]
    L = np.sort(L[(L >= 0) & (L < 2.02)])
    return L[np.r_[True, np.diff(L) > 1.0e-8]]


class Placed(Candidate):
    def index(self, X):
        p = X[:, None] * np.array([1, w, w * w])
        take = np.flatnonzero(polygon(p.ravel(), 0.0).reshape(-1, 3).all(axis=1))
        z = p[take, np.argmax(p[take].real, axis=1)]
        z = z.real + 1j * np.abs(z.imag)
        if self.kind in (10, 11, 12, 13):
            return super().index(X)
        u = z[:, None] * self.angle
        A = np.searchsorted(self.cell, H - u.real).astype("<u2")
        ids = np.zeros(len(X), dtype=int)
        for i, b in zip(take, A):
            key = b.tobytes()
            v = self.table.get(key)
            if v is None:
                self.table[key] = v = self.fresh()
            ids[i] = v
        return ids


def run(item):
    seq, par, k, cap, limit = item
    tick = monotonic()
    a, i, s, j, x, y = par
    cand = (a, atan2(y, x) * 180 / pi, abs(complex(x, y)), 0.0)
    q = Placed(cand, 0)
    q.kind = k
    rng = np.random.default_rng(22271 + 9713 * seq + 37 * k)
    if k < 10:
        q.angle = np.r_[normal, normal * q.u] if k > 0 else normal
        q.cell = levels(q, max(k, 1))
    try:

        def samples():
            # Choose lattice representatives including two adjacent facets
            def add(v):
                t = v / q.L
                b = t.imag / w.imag
                a = t.real + 0.5 * b
                return q.L * (a - round(a) + w * (b - round(b)))

            for z in [
                1 - 2.0e-7 + 7.0e-8j,
                (1 + np.exp(2j * pi / 9)) / 2 - 2.0e-7 + 1.3e-7j,
            ]:
                for h in range(3):
                    p = z * np.exp(2j * pi / 9 * h)
                    yield add(p * q.u)
                    yield add(p / q.u - q.D)
                    for l in range(3):
                        yield add(p - w**l * q.t)
            yield from cosets(q, rng)

        for h, p in enumerate(samples(), 1):
            q.add(p)
            stop = q.nv >= cap or h >= 4500
            if stop or h in (1, 2, 4, 10, 18, 30, 60, 120) or h % 250 == 0:
                v = q.solve(limit if stop else 300)
                if v is False or stop:
                    break
        rec = [seq, k, h, q.nv, len(q.table), v, round(monotonic() - tick, 4), par]
        if v:
            name = "m36-%d-%d.npz" % (seq, k)
            m = set(q.sol.get_model())
            q.save(name)
            q.table = {k: int(v in m) for k, v in q.table.items()}
            q.fresh = lambda: 0
            used = len(q.table)
            worst = None
            for r in range(200):
                pos = q.points + q.L * (rng.random() - 0.5 + w * (rng.random() - 0.5))
                val = q.index(pos / q.u).sum() + q.index(q.u * (pos + q.D)).sum()
                for l in range(3):
                    Y = pos * w**l + q.t
                    Y = Y[polygon(Y, 0)]
                    val += q.index(Y).sum() - len(Y)
                if val > 0:
                    worst = [r, int(val), len(q.table) - used]
                    break
                if val and worst is None:
                    worst = [r, int(val), len(q.table) - used]
                if r == 15 and worst is not None:
                    break
            rec.extend([name, worst])
        return rec
    finally:
        q.sol.delete()


if __name__ == "__main__":
    p, cap, L, *kinds = map(int, sys.argv[1:])
    trials = [(j, par, k, cap, L) for k in kinds for j, par in enumerate(choices())]
    with Pool(p, maxtasksperchild=12) as pool:
        for ans in pool.imap_unordered(run, trials):
            print(json.dumps(ans), flush=True)
