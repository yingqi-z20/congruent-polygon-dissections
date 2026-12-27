"""独立检查基本棋子、逆改写和坐标查询。加 --all-cells 可遍历 9 等分的所有室。"""

from collections import defaultdict
from pathlib import Path
import argparse
import random

import compile as compiler
from verify import ALL, Board, add, row, tile


def shapes(q):
    """在每一种允许的推进步数下，逐格交叉检查棋子和行区间。"""
    m = q // 2
    for tag in "vgfbsc":
        n = 2 * q if tag == "v" else q if tag == "g" else m + 1
        for d in range(1, q if tag in "vg" else 2):
            move = (tag, 2 * q, 3 * q, n, d)
            groups = defaultdict(set)
            for k in range(n):
                for x in range(*row(move, k, m)):
                    p = x, move[2] + k
                    groups[tile(move, *p, q)].add(p)
            assert sum(map(len, groups.values())) == d * (n if tag == "v" else q)
            for (c, u, v), cells in groups.items():
                assert len(cells) == q
                assert {add(c, d, j) for d in (u, v) for j in range(m + 1)} == cells
                r, s = u
                t, w = v
                assert r * r + r * s + s * s == t * t + t * w + w * w == 1
                assert 2 * r * t + r * w + s * t + 2 * s * w in (-2, 1)


def reverse_moves(q):
    compiler.init(q)
    for tag in "FBSC":
        for i in range(q):
            op = compiler.Op(tag, 0, i)
            state, end = compiler.rule(op)
            for o in compiler.lower([op]):
                assert o.tag in "dDfbscG"
                state = compiler.walk(state, o)
            assert state == end


def queries(board, rng):
    """核验若干不同大小的棋盘中，用所有权查询得到的室和重心查询一致。"""
    for e in (1, 2):
        last = board.N - e
        pairs = [(0, 0), (board.L, 0), (0, board.L), (board.L, board.L - 1)]
        for _ in range(5):
            x = rng.randrange(last + 1)
            pairs.append((x, rng.randrange(last - x + 1)))
        for x, y in pairs:
            b = x, y, last - x - y
            result = board.cell(e, b, rng.choice(ALL))
            nums = tuple(map(sum, zip(*result["target6"])))
            assert board.point(nums) == result
            c, u, v = board.lookup(e, b)
            for d in (u, v):
                assert board.lookup(e, add(c, d, board.q // 2)) == (c, u, v)


def exhaustive(board):
    """遍历小样本的全部开室，对每个给定副本，逐室比对它的原型。"""
    found = defaultdict(set)
    for e in (1, 2):
        last = board.N - e
        for x in range(last + 1):
            for y in range(last - x + 1):
                b = x, y, last - x - y
                for p in ALL:
                    result = board.cell(e, b, p)
                    k = result["copy"]
                    key = (e, result["center"], result["sigma"])
                    assert key not in found[k]
                    found[k].add(key)
    assert set(found) == set(range(1, 3 * board.q + 1))
    assert len(found[1]) * board.q == 2 * board.N**2
    assert all(A == found[1] for A in found.values())
    print("全遍历通过", board.N**2 * 6, "个小室", len(found[1]), "室/份", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-cells", action="store_true")
    args = parser.parse_args()
    rng = random.Random(3303963)
    for q in range(3, 22, 2):
        b = Board(Path(__file__).with_name(f"{3 * q}.txt.gz"))
        assert b.q == q
        shapes(q)
        reverse_moves(q)
        queries(b, rng)
        print("通过", 3 * q, "等分", flush=True)
        if args.all_cells and q == 3:
            exhaustive(b)
