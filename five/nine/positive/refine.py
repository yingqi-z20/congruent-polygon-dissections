"""Use targeted boundary samples plus uniformly distributed cosets.
Also recheck every resulting Y by fresh counts.
"""

from probe import probe
from match import Candidate, params0, w
from critical import cosets
from cells import Trial, cases, seeds
from multiprocessing import Pool
from pathlib import Path
from time import monotonic
import numpy as np
import json, sys


def refine(item):
    typ, i, k, path = item
    rng = np.random.default_rng(812395 + i)
    info = [typ, i, k]
    t0 = monotonic()
    if typ == "y":
        if path:
            try:
                x = probe((dict(i=i, k=k, path=path), 1000))
                info.extend(x[2:])
            except ValueError:
                raise
        q = Candidate(params0[i], k)
        try:
            z0 = cosets(q, rng)
            for j in range(1, 50001):
                if j % 4 == 1 or j % 4 == 2:
                    z = next(z0)
                else:
                    z = q.L * ((rng.random() - 0.5) + (rng.random() - 0.5) * w)
                q.add(z)
                last = q.nv >= 1500000 or j == 50000
                if last or j in (3, 30, 200) or j % 800 == 0:
                    val = q.solve(50000 if last else 2500)
                    if val is False or last:
                        break
            info.extend([val, j, q.nv, len(q.table)])
            if val:
                name = "y-%d-%d-%d.npz" % (i, k, j)
                q.save(name)
                info.extend([name, probe((dict(i=i, k=k, path=name), 1000))])
        finally:
            q.sol.delete()
    else:
        q = Trial(list(cases())[i], k)
        try:
            for j in range(30):
                # Include mirror-related samples near the outer edges,
                # also explicitly trigger translated supports.
                z = seeds(rng, 40000)
                h = 4000
                edge = np.exp(2j * np.pi * rng.integers(0, 9, h) / 9) * (
                    1 + (np.exp(2j * np.pi / 9) - 1) * rng.random(h)
                )
                dirs = edge / np.abs(edge)
                for a in (0, 1):
                    y = edge + (2 * a - 1) * dirs * 1.0e-7
                    v = q.u * (y - q.c) + q.t + q.c
                    from cells import apothem, normal

                    sub = v[np.max((v[:, None] * normal).real, axis=1) < apothem]
                    z = np.r_[z, sub]
                val = q.add(z, 30000 if j == 29 else 1000)
                if val is False:
                    break
            info.extend([val, j, q.n, len(q.box)])
            if val:
                np.savez_compressed(
                    "r-%d-%d.npz" % (i, k),
                    cuts=q.levels,
                    keys=np.frombuffer(b"".join(q.box), dtype="<u2").reshape(-1, 9),
                    mask=q.assign[1:],
                )
        finally:
            q.close()
    return [*info, round(monotonic() - t0, 2)]


if __name__ == "__main__":
    tasks = [
        ("y", row[0], row[1], row[7] if row[5] else None)
        for row in map(json.loads, open("critical.jsonl"))
        if row[5] is not False
    ]
    tasks += [
        ("p", int(row.split()[0]), 3, None)
        for row in Path("extended.txt").read_text().splitlines()
        if "end None" in row
    ]
    with Pool(int(sys.argv[1]), maxtasksperchild=1) as p:
        for row in p.imap_unordered(refine, tasks):
            print(json.dumps(row), flush=True)
