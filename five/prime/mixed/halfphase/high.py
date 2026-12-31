"""Check the integer weight records, then account for every nonempty cube."""

from pathlib import Path
import subprocess, sys


def main(exe, directory, file):
    t = Path(directory)
    with open(file) as data:
        ok = subprocess.run(
            [exe], stdin=data, text=True, capture_output=True, check=True
        )
    print(ok.stderr.strip())
    proofs = set()
    for l in ok.stdout.splitlines():
        a, b, z, s, d, k, g, h = map(int, l.split())
        assert k == 3200 and g == -134 and h == 134
        key = (d, a, b, z, s)
        assert key not in proofs
        proofs.add(key)
    prev = None
    for d in [128, 256, 512, 1024, 2048]:
        p = set()
        count = nodes = 0
        for l in (t / f"upper{d}").read_text().splitlines():
            a, b, z = map(int, l.split())
            count += 1
            for s in [-1, 1]:
                if prev is not None and (a // 2, b // 2, z // 2, s) not in prev:
                    continue
                nodes += 1
                key = (d, a, b, z, s)
                if key in proofs:
                    proofs.remove(key)
                else:
                    p.add(key[1:])
        print(
            d,
            "cubes",
            count,
            "tested",
            nodes,
            "by weight",
            nodes - len(p),
            "open",
            len(p),
        )
        prev = p
    assert not prev and not proofs


if __name__ == "__main__":
    main(*sys.argv[1:])
