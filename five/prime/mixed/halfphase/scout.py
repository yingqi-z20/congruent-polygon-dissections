"""Search for positive functionals on the angular grid. Not a proof."""

from gplan import row
import time, sys, subprocess, multiprocessing
from pathlib import Path


def data(x):
    for l in x:
        a, b, z, *t = map(int, l.split())
        yield (a, b, z), t[0] if t else 15


def options(d):
    return {
        256: (4, 8, 7, 128, 1600),
        512: (5, 8, 9, 384, 3000),
        1024: (5, 8, 10, 1024, 4000),
        2048: (6, 12, 11, 2048, 5000),
    }.get(d, (6, 12, 12, 2048, 6000))


def geom(t):
    d, c, t0 = t
    f, r, s, x, v = options(d)
    inp = "".join("%d %d %d %d 0 0\n" % (*k, u) for k, u in c)
    p = subprocess.run(
        ["./fs", str(d), str(f), str(r)],
        input=inp,
        text=True,
        capture_output=True,
        check=True,
    )
    q = subprocess.run(
        ["./progress", *map(str, (d, s, x, v))],
        input=p.stdout,
        text=True,
        capture_output=True,
        check=True,
    )
    return q.stdout, q.stderr


def search(t):
    a, b, z, s, d = t
    k = max(3200, d // (a + 1))
    bound = (65536 * 13 + 2 * k - 1) // (2 * k)
    for mode in [0, 1] if d >= 2048 else [0]:
        res = row((a, b, z, s, d, mode, k, -bound, bound))
        if len(res) > 6:
            return [res]
    if d >= 2048:
        parts = []
        for u, w in [(-bound, 0), (0, bound)]:
            q = row((a, b, z, s, d, 0, k, u, w))
            if len(q) == 6:
                return []
            parts.append(q)
        return parts
    return []


def grid(source, root, d, prev):
    if d <= 1024:
        return source / ("grid12-%d" % d)
    p = root / ("grid%d" % d)
    with (source / "low12").open() as inp, p.open("w") as out:
        subprocess.run(
            ["./cover", str(d), str(prev)], stdin=inp, stdout=out, check=True
        )
    return p


def run(d, d1, jobs, path, src):
    start = time.time()

    def msg(*a):
        print(round(time.time() - start, 1), *a, flush=True)

    root = Path(path)
    root.mkdir(exist_ok=True)
    source = Path(src)
    previous = None if d == 256 else dict(data(open(root / ("left%d" % (d // 2)))))
    with multiprocessing.Pool(jobs) as pool:
        while d <= d1:
            prefix = root / ("prefix%d" % d)
            if previous is not None:
                prefix.write_text("".join("%d %d %d\n" % pt for pt in sorted(previous)))
            pts = grid(source, root, d, prefix)
            todo = []
            for k, _ in data(open(pts)):
                if k[0] * 32 >= d:
                    continue
                m = (
                    15
                    if previous is None
                    else previous.get(tuple(i // 2 for i in k), 0)
                )
                if m:
                    todo.append((k, m))
            msg(d, "start", len(todo), sum(m.bit_count() for k, m in todo))
            tasks = [(d, todo[i : i + 30], 0) for i in range(0, len(todo), 30)]
            out = root / ("geom%d" % d)
            with out.open("w") as f, (root / ("logs%d" % d)).open("w") as g:
                for i, (p, q) in enumerate(pool.imap(geom, tasks)):
                    f.write(p)
                    g.write(q)
                    if i % 80 == 0:
                        msg("geometry", i + 1, len(tasks))
            survived = dict(data(open(out)))
            todo = [
                (*k, s, d)
                for k, m in survived.items()
                for s, w in [(1, 6), (-1, 9)]
                if m & w
            ]
            msg(
                d,
                "after",
                len(survived),
                sum(m.bit_count() for m in survived.values()),
                "jobs",
                len(todo),
            )
            with (root / ("weight%d" % d)).open("w") as f:
                for i, rows in enumerate(pool.imap(search, todo, chunksize=6)):
                    if rows:
                        for r in rows:
                            print(*r, file=f)
                        a, b, z, s = rows[0][:4]
                        survived[a, b, z] &= 9 if s == 1 else 6
                    if i % 2048 == 0:
                        msg("weight", i + 1, len(todo))
            previous = {k: m for k, m in survived.items() if m}
            with (root / ("left%d" % d)).open("w") as f:
                for k, m in previous.items():
                    print(*k, m, file=f)
            msg(d, "open", len(previous), sum(m.bit_count() for m in previous.values()))
            if not previous:
                break
            d *= 2


if __name__ == "__main__":
    run(*map(int, sys.argv[1:4]), *sys.argv[4:6])
