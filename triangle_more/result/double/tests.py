"""针对宏观放大额外核对细格、同向臂配对、全局运动。"""

from collections import defaultdict
from random import Random
from pathlib import Path
from query import ALL, Double, add, three


def exhaustive(B):
    found = defaultdict(set)
    for e in (1, 2):
        n = B.N - e
        for x in range(n + 1):
            for y in range(n - x + 1):
                b = three((x, y), n)
                for tau in ALL:
                    z = B.cell(e, b, tau)
                    idx = z["copy"]
                    key = e, z["start"], z["sigma"]
                    assert key not in found[idx]
                    found[idx].add(key)
    assert set(found) == set(range(1, 6 * B.q + 1))
    assert len(found[1]) * B.q == B.N**2
    assert all(S == found[1] for S in found.values())
    print(
        "全遍历通过",
        6 * B.q,
        "份",
        6 * B.N**2,
        "个小室",
        len(found[1]),
        "室/份",
        flush=True,
    )


def check_points(B):
    rng = Random(477)
    for e in (1, 2):
        coords = []
        for i, j, s in sorted(B.T):
            b = three((B.L * i, B.L * j), B.N - e)
            coords.append(b)
        for i, j, s in sorted(B.R):
            # 测试每个菱形中两个三角形靠近各自边界的格点。
            r = B.L - 1 if s else 0
            b = three((B.L * i + r, B.L * j + r), B.N - e)
            center, u, v = B.lookup(e, b)
            assert center == B.lookup(e, center)[0]
            for d in (u, v):
                c1 = B.partner(e, center, d)
                for c in (center, c1):
                    assert B.lookup(e, add(c, d, B.q // 2)) == (c, u, v)
                assert B.partner(e, c1, d) == center
            if rng.randrange(24) == 0:
                coords.append(b)
        for b in coords:
            data = B.cell(e, b, rng.choice(ALL))
            nums = tuple(map(sum, zip(*data["target6"])))
            assert B.point(nums) == data
    print("坐标核验通过", 6 * B.q, "份", flush=True)


if __name__ == "__main__":
    for q in (1, 3):
        exhaustive(Double(6 * q))
    for q in (5, 7, 11, 13, 17, 21):
        check_points(Double(6 * q))
    small = Double(42, Path(__file__).with_name("short21.txt.gz"))
    assert small.L == 20160 and small.N == 967680
    check_points(small)
