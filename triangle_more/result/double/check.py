"""只凭 rows.txt，核验 48 阶宏观拼法。不依赖求解器。"""

from pathlib import Path
from collections import Counter

if not __debug__:
    raise RuntimeError("核验时请启用断言")

N = 48
GAP = 4
DIR = ((1, 0), (0, 1), (-1, 1))


def shift(z, d, k=GAP):
    return z[0] + k * d[0], z[1] + k * d[1], z[2]


def rotate(z):
    i, j, s = z
    return j, N - 1 - s - i - j, s


def pairs(path=None):
    if path is None:
        path = Path(__file__).with_name("rows.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        y, *entries = line.split()
        y = int(y)
        for q in entries:
            assert q[0] in ("A", "B") and q[1:].isdigit()
            x = int(q[1:])
            u, v = (x, y, 0), (x - (q[0] == "B"), y, 1)
            t = (u, v, shift(u, DIR[0]), shift(v, DIR[0]))
            for _ in range(3):
                yield t
                t = tuple(rotate(p) for p in t)


def rhombus(u, v):
    """返回该菱形两组平行边的轴号。"""
    i, j, s = u
    x, y, h = v
    assert s == 0 and h == 1
    return {(0, 0): (0, 1), (1, 0): (0, 2), (0, 1): (1, 2)}[i - x, j - y]


def verify(path=None):
    all_cells = {
        (i, j, s) for s in (0, 1) for i in range(N - s) for j in range(N - s - i)
    }
    R = {}
    for u, v, w, t in pairs(path):
        allowed = rhombus(u, v)
        assert allowed == rhombus(w, t)
        ((a, k),) = [
            (a, k)
            for a in allowed
            for k in (GAP, -GAP)
            if shift(u, DIR[a], k) == w and shift(v, DIR[a], k) == t
        ]
        for pos in (u, v, w, t):
            assert pos in all_cells and pos not in R
            R[pos] = (
                u if pos in (u, v) else w,
                a,
                k if pos in (u, v) else -k,
                v if pos in (u, v) else t,
            )
    assert len(R) == 4 * 564
    T = all_cells - set(R)
    assert len(T) == 48 and all(s == 0 for x, y, s in T)
    match = {}
    for a, d in enumerate(DIR):
        pending = T.copy()
        while pending:
            # 在每条线的某一段中，从没有前驱的端点起作强制配对。
            z = min(t for t in pending if shift(t, d, -GAP) not in pending)
            z1 = shift(z, d)
            assert z1 in pending
            match[z, a] = GAP
            match[z1, a] = -GAP
            pending -= {z, z1}
    assert len(match) == 3 * len(T)
    return R, T, match


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?")
    args = parser.parse_args()
    R, T, M = verify(args.path)
    print("宏观区域核验通过")
    print("三角形数", N * N, "菱形对数", len(R) // 4, "独立正三角形数", len(T))
    print(
        "分方向统计菱形对数",
        {i: sum(v[1] == i for v in R.values()) // 4 for i in range(3)},
    )
    print(
        "分方向统计独立正三角形的配对数",
        dict(Counter(i for (z, i), k in M.items() if k > 0)),
    )
