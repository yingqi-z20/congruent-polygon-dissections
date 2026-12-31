"""Replay the range 1/32 <= a/h < 7/16 using --audit binaries."""

import sys, subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor


def pairlist(f):
    for l in open(f):
        x = tuple(map(int, l.split()))
        assert len(x) == 3
        yield x


def check(root, files, jobs):
    parents = None
    for (d, r, k), f in zip([(256, 6, 7), (512, 8, 8), (1024, 9, 9)], files):
        active = []
        for a, b, z in pairlist(f):
            if not d // 32 <= a < d * 7 // 16:
                continue
            if (
                3 * d // 64 <= a < 5 * d // 64
                and b < 13 * d // 32
                and z >= 27 * d // 32
            ):
                continue
            mask = 15 if parents is None else parents.get((a // 2, b // 2, z // 2), 0)
            if mask:
                active.append((a, b, z, mask))

        def scan(i):
            q = "".join("%d %d %d %d 0 0\n" % w for w in active[i::jobs])
            t = subprocess.run(
                [root, str(d), str(r), str(k)],
                input=q,
                capture_output=True,
                text=True,
                check=True,
            )
            return [list(map(int, l.split())) for l in t.stdout.splitlines()]

        with ThreadPoolExecutor(jobs) as p:
            found = sum(p.map(scan, range(jobs)), [])
        parents = {(a, b, z): m for a, b, z, m, _, _ in found}
        print(
            d,
            "tested",
            len(active),
            sum(u[3].bit_count() for u in active),
            "open",
            len(parents),
            sum(w.bit_count() for w in parents.values()),
            flush=True,
        )
    if parents:
        print(*list(parents.items())[:12])
        raise SystemExit(1)


if __name__ == "__main__":
    assert len(sys.argv) == 6
    check(sys.argv[1], sys.argv[3:], int(sys.argv[2]))
