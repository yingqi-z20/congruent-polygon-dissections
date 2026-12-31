"""Exact replay of the small-angle search, independently of the LP proposals."""

from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys


def dimensions(d):
    if d == 256:
        return 4, 8, 7, 128, 1600
    if d == 512:
        return 5, 8, 9, 384, 3000
    if d == 1024:
        return 5, 8, 10, 1024, 4000
    if d == 2048:
        return 6, 12, 11, 2048, 5000
    return 6, 12, 12, 2048, 6000


def run(exe, *args, text=None, file=None):
    return subprocess.run(
        [str(exe), *map(str, args)],
        stdin=file,
        input=text,
        capture_output=True,
        text=True,
        check=True,
    )


def weight_map(path, file, lower=3200):
    # gamma returns the parameters for the verified rows only.
    with open(file) as stream:
        p = run(path / "gamma", file=stream)
    print(p.stderr.strip(), flush=True)
    slots = defaultdict(list)
    for line in p.stdout.splitlines():
        a, b, z, s, d, k, g, h = map(int, line.split())
        assert k <= max(lower, d // (a + 1))
        slots[d, a, b, z, s].append((g, h))
    for (d, a, b, z, s), inside in slots.items():
        k = max(lower, d // (a + 1))
        rad = (13 * 65536 + 2 * k - 1) // (2 * k)
        end = -rad
        for left, right in sorted(inside):
            assert left <= end
            end = max(end, right)
        assert end >= rad
    return set(slots)


def count(boxes):
    return len(boxes), sum(x.bit_count() for x in boxes.values())


def checked(rows, before):
    remain = {}
    for line in rows.splitlines():
        a, b, z, m, _, _ = map(int, line.split())
        key = (a, b, z)
        assert key not in remain and 0 < m <= 15 and (m & before[key]) == m
        remain[key] = m
    return remain


def passes(path, d, jobs, boxes):
    f, h, k, n, limit = dimensions(d)
    rows = list(boxes.items())

    def batch(i):
        part = rows[i : i + 80]
        raw = "".join("%d %d %d %d 0 0\n" % (*q, m) for q, m in part)
        p = run(path / "fs", d, f, h, text=raw)
        a = checked(p.stdout, dict(part))
        q = run(path / "progress", d, k, n, limit, text=p.stdout)
        b = checked(q.stdout, a)
        line = q.stderr.split()
        assert int(line[0]) == count(a)[1]
        return b, count(a), int(line[2]), int(line[4])

    out = {}
    c = s = nodes = stops = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for result, (length, bits), visited, limited in pool.map(
            batch, range(0, len(rows), 80)
        ):
            out.update(result)
            c += length
            s += bits
            nodes += visited
            stops += limited
    print(
        d,
        "forced",
        c,
        s,
        "propagated",
        *count(out),
        "nodes",
        nodes,
        "limits",
        stops,
        flush=True,
    )
    return out


def local(path, d, jobs, boxes):
    rows = list(boxes.items())

    def batch(i):
        part = rows[i : i + 16]
        raw = "".join("%d %d %d %d 0 0\n" % (*q, m) for q, m in part)
        p = run(path / "fs", d, 5, 8, text=raw)
        a = checked(p.stdout, dict(part))
        q = run(path / "orb", d, 9, 9, text=p.stdout)
        b = checked(q.stdout, a)
        assert int(q.stderr.split()[0]) == len(a)
        return b, count(a)

    out = {}
    c = s = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for result, (length, bits) in pool.map(batch, range(0, len(rows), 16)):
            out.update(result)
            c += length
            s += bits
    print(d, "second grid", c, s, "local", *count(out), flush=True)
    return out


def getgrid(path, d, before):
    args = []
    if before is not None:
        prefix = path / f"parents{d}"
        prefix.write_text("".join("%d %d %d\n" % k for k in sorted(before)))
        args.append(prefix)
    with (path / "low12").open() as poly:
        p = run(path / "cover", d, *args, file=poly)
    current = {}
    for line in p.stdout.splitlines():
        key = tuple(map(int, line.split()))
        assert len(key) == 3 and key not in current
        if key[0] * 32 >= d:
            continue
        par = tuple(u // 2 for u in key)
        current[key] = 15 if before is None else before[par]
    return current


def stage(path, d, jobs, proofs, before):
    cubes = getgrid(path, d, before)
    print(d, "start", *count(cubes), flush=True)
    passes_here = passes(path, d, jobs, cubes)
    keep = {}
    used = 0
    for (a, b, z), m in passes_here.items():
        for sign, mask in ((-1, 9), (1, 6)):
            key = (d, a, b, z, sign)
            if key in proofs:
                assert m & mask
                proofs.remove(key)
                used += 1
                m &= ~mask
        if m:
            keep[a, b, z] = m
    print(d, "weights", used, "open", *count(keep), flush=True)
    if d == 4096 and keep:
        keep = local(path, d, jobs, keep)
    with (path / f"left{d}").open("w") as stream:
        for key, v in sorted(keep.items()):
            print(*key, v, file=stream)
    return keep


def main(work, jobs, file, high):
    if not __debug__:
        raise RuntimeError("Verification requires assertions")
    path = Path(work).resolve()
    proofs = weight_map(path, file)
    before = None
    for d in (256, 512, 1024, 2048, 4096, 8192):
        before = stage(path, d, int(jobs), proofs, before)
    assert not proofs
    # A separate complete exclusion on each side of h=65536.
    raw = "".join("%d %d %d %d 0 0\n" % (*q, m) for q, m in sorted(before.items()))
    q = run(path / "progress", 8192, 10, 1024, 2000, 65536, text=raw)
    print("h<=65536", q.stderr.strip(), flush=True)
    assert int(q.stderr.split()[0]) == count(before)[1] and not q.stdout
    needed = {
        (8192, *q, sign)
        for q, m in before.items()
        for sign, mask in ((-1, 9), (1, 6))
        if m & mask
    }
    assert weight_map(path, high, 65536) == needed
    print("h>=65536 weights", len(needed))
    print("uncovered 0 unused 0")


if __name__ == "__main__":
    main(*sys.argv[1:])
