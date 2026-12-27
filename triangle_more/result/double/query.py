"""查询正三角形 6q 等分的精确坐标。q 为正奇数。"""

from pathlib import Path
import argparse
import json
import sys

from check import DIR, GAP, N, verify

COORD = Path(__file__).resolve().parents[1] / "coordinates"
sys.path.insert(0, str(COORD))
from verify import ALL, UN, Board, add, permute


def three(p, value=0):
    return (*p, value - sum(p))


def neg(p):
    return tuple(-x for x in p)


class Double:
    def __init__(self, copies, file=None):
        if copies < 6 or copies % 12 != 6:
            raise ValueError("这里查询 6 乘正奇数的情形")
        self.R, self.T, self.match = verify()
        self.q = q = copies // 6
        self.base = None
        if q in (1, 3) and file is None:
            self.L = q
        else:
            self.base = Board(file or COORD / f"{3 * q}.txt.gz")
            assert self.base.q == q
            self.L = self.base.N
        self.N = N * self.L
        self.s = GAP * self.L
        assert self.L % q == 0 and self.s > q // 2

    def block(self, e, b):
        assert e in (1, 2) and sum(b) == self.N - e and min(b) >= 0
        i, r = divmod(b[0], self.L)
        j, t = divmod(b[1], self.L)
        return i, j, int(r + t > self.L - e)

    def lookup(self, e, b):
        """返回细棋盘中所在棋子的中心与两臂方向。"""
        L, q = self.L, self.q
        z = self.block(e, b)
        if z in self.T:
            i, j, _ = z
            local = three((b[0] - i * L, b[1] - j * L), L - e)
            if self.base is not None:
                c, u, v = self.base.lookup(e, local)
            elif q == 1 or (e == 1 and local[1] == 0):
                c = three((q // 2, 0), L - e)
                u = three(DIR[0])
                v = neg(u)
            else:
                c = three((0, 2 - e), L - e)
                u, v = three(DIR[0]), three(DIR[1])
            return add(c, three((i * L, j * L), self.N - L)), u, v
        up, a, _, down = self.R[z]
        i, j, _ = up
        h = (i - down[0], j - down[1])
        r, t = b[0] - i * L, b[1] - j * L
        # 表中每条轴取一个使其对应格阵坐标递增的方向。
        if h == (0, 0):
            p = (r, t)
            axes = (0, 1)
        elif h == (1, 0):
            p = (r + t + e - 1, t)
            axes = (0, 2)
        else:
            assert h == (0, 1)
            p = (r, r + t + e - 1)
            axes = (2, 1)
        assert min(p) >= 0 and max(p) < L and a in axes
        d = three(DIR[a])
        if h == (0, 1) and a == 2:
            d = neg(d)
        c = add(b, d, q // 2 - p[axes.index(a)] % q)
        return c, d, neg(d)

    def partner(self, e, c, d):
        """有向臂的配对项，与 c 相差正或负 s 个单位。"""
        z = self.block(e, c)
        (a,) = [i for i, u in enumerate(DIR) if d[:2] in (u, neg(u))]
        if z in self.T:
            k = self.match[z, a]
        else:
            _, axis, k, _ = self.R[z]
            assert a == axis
        return add(c, three(DIR[a]), k * self.L)

    def cell(self, e, b, tau):
        # 先暂时将每条臂视作单独出现，恢复中心、置换和臂上的步数。
        result = Board.cell(self, e, b, tau)
        sigma, Q, c = result["sigma"], result["Q"], result["center"]
        (d,) = [u for u in result["arms"] if permute(sigma, u) == UN]
        other = self.partner(e, c, d)
        c1, u, v = self.lookup(e, other)
        assert c1 == other and d in (u, v) and self.partner(e, c1, d) == c
        offset = 0 if other == add(c, d, self.s) else self.s
        start = add(c, d, -offset)
        assert other == add(c, d, self.s - 2 * offset)
        if offset:
            result["source6"] = [add(z, UN, -6 * offset) for z in result["source6"]]
            result["copy"] += 3 * self.q
        result.update(offset=offset, start=start)
        assert [
            permute(Q, add(z, UN, 6 * (offset + result["j"])))
            for z in result["source6"]
        ] == result["target6"]
        assert all(min(z) >= 0 and sum(z) == 6 * self.N for z in result["source6"])
        return result

    point = Board.point


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("copies", type=int)
    parser.add_argument("--base", type=Path)
    g = parser.add_mutually_exclusive_group()
    g.add_argument("--point", type=int, nargs=3, metavar=("X", "Y", "Z"))
    g.add_argument("--cell", type=int, nargs=4, metavar=("E", "I", "J", "PERM"))
    args = parser.parse_args()
    try:
        b = Double(args.copies, args.base)
    except FileNotFoundError as exc:
        if args.base is not None or exc.filename == str(
            Path(__file__).with_name("rows.txt")
        ):
            parser.error(f"缺少证书文件 {exc.filename}")
        q = args.copies // 6
        parser.error(
            f"缺少 {3 * q}.txt.gz，请在本目录先运行 python3 ../coordinates/compile.py {q} --out . "
            f"再用 --base {3 * q}.txt.gz 指定证书"
        )
    except ValueError as exc:
        parser.error(str(exc))
    if args.cell:
        e, i, j, r = args.cell
        assert 0 <= r < 6
        result = b.cell(e, three((i, j), b.N - e), ALL[r])
    elif args.point:
        result = b.point(args.point)
    else:
        result = dict(
            copies=6 * b.q,
            q=b.q,
            L=b.L,
            N=b.N,
            s=b.s,
            triangles_per_copy=b.N**2 // b.q,
            verified=True,
        )
    print(json.dumps(result, ensure_ascii=False))
