"""Fresh samples for saved polygons and continue unresolved SAT instances."""

from cells import Trial, seeds, cases
from multiprocessing import Pool
from pathlib import Path
import json, sys, time
import numpy as np


def extend(r):
    t0 = time.monotonic()
    i, k = r["i"], r["k"]
    p = list(cases())[i]
    if r["status"]:
        data = np.load(r["path"])
        a = Trial(p, k)
        assert np.allclose(data["parameters"], p) and np.allclose(
            data["cuts"], a.levels
        )
        a.box = {v.tobytes(): j + 1 for j, v in enumerate(data["keys"])}
        a.reps = [0] * len(a.box)
        z = seeds(np.random.default_rng(140021 + i), 65536)
        x = z - a.c
        ns = np.r_[False, data["mask"]]
        q = a.index(
            np.concatenate(
                [
                    x,
                    x * a_rotation,
                    x * a_rotation**2,
                    (x - a.t) / a.u,
                    (x.conj() - a.t) / a.u,
                ]
            )
        ).reshape(5, -1)
        cover = np.r_[ns, np.zeros(len(a.box) + 1 - len(ns), dtype=np.int8)][q].sum(
            axis=0
        )
        print(i, "fresh", np.bincount(cover, minlength=6).tolist(), flush=True)
        a.close()
    a = Trial(p, k)
    rng = np.random.default_rng(350000 + i)
    try:
        for b in [512, 2048, 8192, 32768] + [65536] * 10:
            res = a.add(seeds(rng, b), 50000)
            if res is not True:
                break
        print(
            i,
            "end",
            str(res),
            a.n,
            a.cons,
            len(a.box),
            round(time.monotonic() - t0, 4),
            flush=True,
        )
        if res:
            np.savez_compressed(
                "expanded-%d-%d.npz" % (i, k),
                parameters=p,
                cuts=a.levels,
                keys=np.frombuffer(b"".join(a.box), dtype="<u2").reshape(-1, 9),
                mask=a.assign[1:],
            )
    finally:
        a.close()


from cells import w as a_rotation

if __name__ == "__main__":
    rows = [
        json.loads(line)
        for f in sys.argv[2:]
        for line in Path(f).read_text().splitlines()
    ]
    with Pool(int(sys.argv[1]), maxtasksperchild=1) as pool:
        pool.map(extend, [r for r in rows if r["status"] is not False], chunksize=1)
