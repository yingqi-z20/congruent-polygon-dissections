"""Targeted reproducibility checks for the nonagon notes.

The "logs" stage reads past output. Other stages run the named verifiers.
This does not verify the mathematical reductions in the notes.
"""

import argparse
from collections import Counter
from difflib import unified_diff
from itertools import product
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MIXED, POSITIVE, DIRECT = [ROOT / s for s in ("mixed", "positive", "direct")]
PY = [sys.executable, "-B"]


def compare(s, t, name):
    if s.strip() != t.strip():
        out = unified_diff(t.splitlines(), s.splitlines(), "saved", "replayed", n=1)
        raise ValueError(f"{name} differs\n" + "\n".join(list(out)[:20]))


def run(cwd, cmd, data=None):
    p = subprocess.run(
        cmd,
        cwd=cwd,
        input=data,
        stdout=subprocess.PIPE,
        text=True,
        check=True,
        env={**os.environ, "PYTHONHASHSEED": "0"},
    )
    return p.stdout


def cpp(folder, name, work):
    exe = work / name
    run(
        folder,
        [
            os.getenv("CXX", "c++"),
            "-std=c++17",
            "-O3",
            "-ffp-contract=off",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
            f"{name}.cpp",
            "-o",
            exe,
        ],
    )
    return exe


def rerun(folder, name, log=None, data=None):
    print("run", folder.name, name, flush=True)
    result = run(folder, PY + [name + ".py"], data)
    compare(result, (folder / ((log or name) + ".txt")).read_text(), name)


def check_logs():
    direct = DIRECT / "logs"

    def lines(name, folder=MIXED):
        return (folder / f"{name}.txt").read_text().splitlines()

    def trim(l):
        return [re.sub(r" cpu[= ].*$", "", a) for a in l]

    def forest(row, roots, arity, field):
        # Every split replaces one leaf by exactly arity children.
        nodes = int(re.search(r"nodes=(\d+)", row)[1])
        leaves = sum(
            map(int, re.search(field + r"=([0-9,]+)", row)[1].strip(",").split(","))
        )
        assert roots <= leaves <= nodes
        assert nodes - roots == arity * (nodes - leaves), row
        return leaves

    def keys(name, pattern, expected, folder=MIXED, miss=r"miss=0"):
        rows = lines(name, folder)
        actual = []
        for row in rows:
            match = re.match(pattern, row)
            assert match, (name, row)
            if miss:
                assert re.search(r"(^| )" + miss + r"( |$)", row), row
            actual.append(tuple(map(int, match.groups())))
        assert Counter(actual) == Counter(expected), name
        print("log", name, len(rows))
        return rows

    a = keys("half-local", r"band (\d+)/16 ", [(i,) for i in range(16)], direct, None)
    assert trim(a) == trim(lines("half-raptor", direct))
    assert sum(int(re.search(r"leaves (\d+)", row)[1]) for row in a) == 277733
    for name, orders, n in [("large", [0], 128), ("small", [4, 8, 10, 14], 1)]:
        rows = keys(
            name + "-raptor",
            rf"s=(\d+) part=(\d+)/{n} ",
            product(orders, range(n)),
            direct,
            "unresolved=0",
        )
        root_count = {0: 1, 4: 1, 8: 2, 10: 2, 14: 3}
        total = 0
        for row in rows:
            s = int(re.match(r"s=(\d+)", row)[1])
            total += forest(row, root_count[s], 2, "closed")
        assert total == (25177624 if name == "large" else 196100)

    orders = [1, 2, 4]
    real = keys(
        "ap_real", r"(\d+) (\d+) (-?\d+) ", product(orders, range(1, 5), [-1, 0, 1])
    )
    other = keys(
        "ap_complex",
        r"(\d+) (\d+) (-?\d+) frame=(\d+) ",
        [*product(orders, range(5), [-1, 0, 1], [0]), (2, 4, 0, 1)],
    )
    assert trim(real + other) == trim(lines("ap_checked"))
    for dim, rows, target in [(1, real, 2683), (2, other, 159937)]:
        subtotal = 0
        for row in rows:
            off = int(row.split()[2]) != 0
            subtotal += forest(row, (6 if off else 2) ** dim, 2 ** (dim + off), "hits")
        assert subtotal == target
    low, high = [2, 4, 8], [1, 5, 7]
    for prefix, a, b, values in [
        ("six", low, high, [1, 2, 4, 5, 7, 8]),
        ("eight", high, low, [1, 5, 7, 11, 13, 17]),
    ]:
        keys(prefix + "_axis", r"A beta=(\d+) angle=(\d+) ", product(range(2), a))
        keys(prefix + "_e3b", r"E3b k=(\d+) ", [(k,) for k in values])
        centred = list(product([2], [0], b))
        if prefix == "six":
            centred.extend(product([1], range(2), a))
        keys(prefix + "_centred", r"B(\d) alpha=(\d) angle=(\d+) ", centred)
    keys("six_e2", r"E2 k=(\d+) ", [(k,) for k in orders])
    keys(
        "eight_lines",
        r"k=(\d+) line=(\d+) pair=(\d+) ",
        product(high, range(4), range(7)),
    )
    keys("all_e3b", r"E3b all ", [()])
    keys(
        "turn",
        r"m=(\d+) a=(\d+) lo=(-?\d+) hi=(-?\d+) ",
        [
            (m, k, start, end)
            for m, angles, bound in [(9, orders, 4 << 26), (18, high, 6 << 26)]
            for k in angles
            for start, end in [
                (-bound, 0),
                (19173961 if (m, k) == (9, 1) else 0, bound),
            ]
        ],
    )
    keys("coaxis", r"a=(\d+) k=(\d+) L=12 ", product(range(2), range(36)))
    d = 1 << 20
    centered = keys(
        "continuous",
        rf"ty=(\d+) al=(\d+) a=(\d+) da={d} ",
        [
            (ty, al, (2 * i + 1) * d)
            for ty, al, n in [(1, 0, 72), (1, 1, 72), (2, 0, 144)]
            for i in range(n)
        ],
        miss="misses=0",
    )
    shifted = keys(
        "axis_all", rf"beta=2 a=(\d+) da={d} ", [((2 * i + 1) * d,) for i in range(144)]
    )
    for rows, total in ((centered, 16670338), (shifted, 5132060)):
        assert sum(int(re.search(r"boxes=(\d+)", r)[1]) for r in rows) == total
    print("saved geometry logs: checked indices and counts only", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "stages",
        nargs="*",
        help="logs, basic, core, angles, colors, algebra, transfer, search",
    )
    stages = parser.parse_args().stages or ["logs", "basic", "core", "angles", "colors"]
    for name in stages:
        if name == "logs":
            check_logs()
        elif name == "basic":
            for script in ("block_check", "stripes", "freeze", "signed240"):
                rerun(POSITIVE, script)
            for script in (
                "sector9",
                "ray9",
                "sector18",
                "line18",
                "line3",
                "tilt3",
                "lucas9",
            ):
                rerun(MIXED, script)
        elif name == "core":
            rerun(MIXED, "tree_check", "tree270")
            rerun(MIXED, "dual_check", "dual81")
            for script in ("field9", "sub12", "wide"):
                rerun(MIXED, script)
        elif name == "algebra":
            for script in (
                "angles",
                "four",
                "triple",
                "schur",
                "six",
                "eight",
                "thirtysix",
                "transfer1",
                "planes1",
                "planes24",
                "moments1",
                "moments3",
                "zero3",
                "rank3c",
            ):
                rerun(MIXED, script)
        elif name == "search":
            rerun(POSITIVE, "search_counts")
        elif name == "transfer":
            for script in ("rhs24", "moments24"):
                rerun(MIXED, script)
            with tempfile.TemporaryDirectory() as td:
                path = Path(td) / "orbits.txt"
                print("run transfer3 -> planes3", flush=True)
                binary = cpp(MIXED, "transfer3", Path(td))
                with path.open("wb") as f:
                    result = subprocess.run(
                        [binary],
                        cwd=MIXED,
                        stdout=f,
                        stderr=subprocess.PIPE,
                        text=True,
                        check=True,
                    )
                compare(
                    result.stderr, (MIXED / "transfer3.txt").read_text(), "transfer3"
                )
                with path.open("rb") as f:
                    assert sum(1 for line in f) == 589686
                summary = run(MIXED, PY + ["planes3.py", path])
                compare(summary, (MIXED / "planes3.txt").read_text(), "planes3")
        elif name == "angles":
            with tempfile.TemporaryDirectory() as td:
                print("run direct angles and mixed ratios", flush=True)
                binary = cpp(DIRECT, "angles", Path(td))
                compare(
                    run(DIRECT, [binary]),
                    (DIRECT / "logs/angles.txt").read_text(),
                    "angles",
                )
                binary = cpp(MIXED, "ratios", Path(td))
                rerun(MIXED, "ratios", data=run(MIXED, [binary]))
        elif name == "colors":
            with tempfile.TemporaryDirectory() as td:
                print("run fivecol | fivegame", flush=True)
                binary = cpp(POSITIVE, "fivegame", Path(td))
                data = run(POSITIVE, PY + ["fivecol.py"])
                result = run(POSITIVE, [binary], data)
                compare(result, (POSITIVE / "fivecol.txt").read_text(), "fivecol")
        else:
            parser.error("unknown stage " + name)
        print("PASS", name, flush=True)


if __name__ == "__main__":
    main()
