"""从正向轮廓动作生成 21 份短证书，并独立计算所需的最小带宽。"""

import argparse
import gzip
from pathlib import Path

if not __debug__:
    raise RuntimeError("核验时请启用断言")

H = 28
Q = 7
SOURCE = Path(__file__).with_name("recipe.txt")


def runs():
    for word in SOURCE.read_text(encoding="ascii").split():
        row, _, count = word[1:].partition("*")
        tag = word[0]
        n = Q if tag in ("v", "g") else 4
        y = int(row)
        d = int(count) if count else 1
        assert tag in "vgfbsc" and 0 <= y <= H - n
        assert 1 <= d < Q and (tag in "vg" or d == 1)
        yield tag, y, n, d


def build():
    moves = []
    front = [0] * H
    for tag, y, n, d in runs():
        # 左端点等于 X+lo[k]，本行的棋子宽度为 lengths[k]。
        lo = [0] * n
        lengths = [d] * n
        if tag in "sg":
            lo = [-k for k in range(n)]
        if tag == "b":
            lo[-1] = -3
        if tag == "c":
            lo = [0, 2, 1, 0]
        if tag in "fc":
            lengths[0] = 4
        if tag in "bs":
            lengths[-1] = 4
        starts = [front[y + k] - lo[k] for k in range(n)]
        x = max(starts)
        assert all((x - a) % Q == 0 for a in starts)
        front[y : y + n] = [x + lo[k] + lengths[k] for k in range(n)]
        moves.append((tag, x, y, n, d))
    # 第一条带前七行的右端点为 W-y，其余各行为 W。
    w = max(a + (i if i < Q else 0) for i, a in enumerate(front))
    # 第二条带用七次批量竖条，把第一条带的斜边移到底部。
    for i in range(Q, 0, -1):
        y = i + H - Q
        x = max(front[i:y])
        assert all((x - a) % Q == 0 for a in front[i:y])
        front[i:y] = [x + 1] * (H - Q)
    w = max(w, max(a + max(i + Q - H, 0) for i, a in enumerate(front)))
    assert w % Q == 0
    assert (w, len(moves)) == (1120, 419)
    return w, moves


def material():
    width, moves = build()
    body = "".join(f"{t} {x} {y} {n} {d}\n" for t, x, y, n, d in moves)
    return f"{Q} {H} {width}\n{body}".encode("ascii")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    data = material()
    if args.out:
        with (
            args.out.open("wb") as raw,
            gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as f,
        ):
            f.write(data)
    with gzip.open(SOURCE.with_name("short21.txt.gz"), "rb") as f:
        assert f.read() == data
    print("21 份短证书核对通过，H = 28，W = 1120，N = 20160")
