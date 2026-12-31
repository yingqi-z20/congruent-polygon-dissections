"""Verify both signs of Im(v) in each small-translation chart before use."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from shutil import copyfile
import os
import subprocess as sp
from tempfile import TemporaryDirectory
import argparse

import derive
import focus
import weights

HERE = Path(__file__).resolve().parent
RECORDS = weights.ARC


def charts():
    for ell in (15, -15):
        for sign in (-1, 1):
            n = 4096 if ell == 15 and sign == 1 else 8192
            for t in (-1, 1):
                yield 0, ell, 1, 13, t, n, 4096, 5, sign
            yield 0, ell, 2, 14, 1, 8192, 4096, (4 if sign < 0 else 5), sign
        yield 0, ell, 2, 14, 3, 8192, 4096, 5, 1
        for t in (3, 5):
            yield 0, ell, 1, 16, t, 16384, 8192, 14, 1
        for t in (5, 7):
            yield 0, ell, 3, 16, t, 8192, 4096, 6, -1
        for t in (-1, 1):
            yield 0, ell, 5, 11, t, 8192, 4096, 7, 1
    for ell in (16, -16):
        for t in (2, 4):
            yield 1, ell, 1, 16, t, 16384, (8192 if t == 2 else 4096), 14, 1
        for t in (0, 2, 4):
            yield 1, ell, 2, 14, t, 8192, 4096, 5, 1


def commands(z):
    j, ell, a, b, t, n, m, g2, sign = z
    if (a, b) not in {(1, 13), (2, 14), (5, 11), (1, 16), (3, 16)}:
        raise ValueError("unsupported lift")
    for side in (-1, 1):
        radius = 6
        if (ell, b, t, side) == (15, 13, -1, -1):
            radius = 7
        if (ell, b, a, t, side) == (15, 16, 1, 5, -1):
            radius = 8
        yield (radius, j, 13, int(ell < 0), a, b, t, n, m, g2, ell, side, sign, sign)


def prepare(dest, cxx, opts):
    src = (derive.BASE / "penta.hpp").read_text()
    if src.count(" <= 80") != 3:
        raise ValueError("unexpected plane bounds")
    (dest / "penta.hpp").write_text(src.replace(" <= 80", " <= 640"))
    copyfile(HERE / "charts.hpp", dest / "charts.hpp")
    tool = dest / "normal_check"
    sp.run([cxx, *opts, weights.SOURCE / "vertex.cpp", "-o", tool], check=True)
    lines = []
    for name in ("顶点方向权重", "顶点方向补表"):
        lines.extend((RECORDS / f"{name}.txt").read_text("ascii").splitlines())
    weights.read(lines, tool, 0)
    with (dest / "normal.inc").open("w") as f:
        for line in lines:
            r = list(map(int, line.split()))
            print(
                "{"
                + ",".join(map(str, r[1:9]))
                + ",{"
                + ",".join(map(str, r[9:13]))
                + "}},",
                file=f,
            )
    program = dest / "tangent"
    sp.run([cxx, *opts, "-I", dest, HERE / "tangent.cpp", "-o", program], check=True)
    return program


def generate(dest, cxx, opts, jobs=1):
    program = prepare(dest, cxx, opts)
    req = list(charts())
    todo = [args for z in req for args in commands(z)]
    if len(req) != 36 or len(set(todo)) != 72:
        raise ValueError("incomplete list")

    def solve(args):
        p = sp.run([program, *map(str, args)], capture_output=True, text=True)
        data = list(map(int, p.stdout.split()))
        if p.returncode or p.stderr or tuple(data[:-5]) != args or data[-1]:
            raise RuntimeError(args, p.stdout, p.stderr)
        return data

    with ThreadPoolExecutor(jobs) as pool:
        rows = list(pool.map(solve, todo))
    for row in rows:
        print("chart", *row)
    print(
        "charts",
        len(req),
        "tests",
        len(rows),
        "nodes",
        sum(row[-5] for row in rows),
        "max vertices",
        max(row[-3] for row in rows),
        flush=True,
    )
    with (dest / "charts.inc").open("w") as f:
        for z in req:
            print("{" + ",".join(map(str, z)) + "},", file=f)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        home = Path(d)
        derive.build(home / "base")
        path = focus.build(home / "base/p29", home / "extra")
        generate(
            path,
            args.cxx,
            [
                "-O3",
                "-std=c++17",
                "-ffp-contract=off",
                "-Wall",
                "-Wextra",
                "-D_GLIBCXX_ASSERTIONS",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
            ],
            args.jobs,
        )
