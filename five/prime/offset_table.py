"""Assemble and re-run a disjoint partition of the real sixfold offset problem."""

import argparse
import os
import re
import subprocess as sp
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction
from pathlib import Path
from time import monotonic

from offset import SRC, check

BASIC = "base"
BANK = ("bank", "focus", "local", "boost")
MODES = (BASIC, "fine", *BANK)
ROOT = Path(__file__).resolve().parents[2]
DIR = {23: "二十三边形", 29: "二十九边形"}


def name(t):
    return "-".join(map(str, t)) + ".txt"


def get_input(f, mode, p):
    if not f.exists() or not f.stat().st_size:
        return
    if "unresolved=0 " not in f.read_text():
        return
    t = tuple(map(int, f.stem.split("-")))
    if t[0] != p or len(t) != 4:
        raise ValueError(f)
    text = f.read_text()
    err = f.with_suffix(".err").read_text()
    check(t, text, err)
    return t, mode, text.rstrip()


def assemble(p, sources):
    # A finer result must replace a full interval. Duplicate interiors are
    # never counted twice. The order of --add decides exact ties.
    values = {}
    for mode, directory in sources:
        if mode not in MODES:
            raise ValueError(mode)
        for f in Path(directory).glob(f"{p}-[01]-*-*.txt"):
            got = get_input(f, mode, p)
            if got:
                values[got[0]] = got
    for t, mode, text in sorted(
        values.values(), key=lambda r: (r[0][1], Fraction(r[0][3], r[0][2]), r[0][2])
    ):
        n, b, m, j = t
        if not any((n, b, m >> d, j >> d) in values for d in range(1, m.bit_length())):
            yield f"mode {mode}\n{text}\n"


def parse(p, body):
    rows = body.splitlines()
    if not rows or len(rows) % 3:
        raise ValueError("expected triples")
    for r in range(0, len(rows), 3):
        mode = rows[r].removeprefix("mode ")
        if mode not in MODES or rows[r] != f"mode {mode}":
            raise ValueError(rows[r])
        m = re.match(r"n=(\d+) beta=(\d+) a=(\d+)/(\d+) ", rows[r + 1])
        if not m:
            raise ValueError(rows[r + 1])
        n, b, j, den = map(int, m.groups())
        if n != p or b not in (0, 1) or not (0 <= j < den <= 2**21) or den & (den - 1):
            raise ValueError(m.groups())
        t = n, b, den, j
        text = "\n".join(rows[r + 1 : r + 3])
        leaves, made = check(t, text, "")
        parts = [
            tuple(map(int, u)) for u in re.findall(r"(\d+):(\d+)/(\d+)", rows[r + 2])
        ]
        if len({i for i, _, _ in parts}) != len(parts) or any(
            i > 11 or a > z for i, a, z in parts
        ):
            raise ValueError(t)
        reuse = sum(a for i, a, _ in parts if i == 11)
        if reuse and mode not in BANK:
            raise ValueError(t, mode)
        yield t, mode, (leaves, made, reuse)


def audit(p, body, partial=False):
    count = [Counter(), Counter()]
    end = [Fraction(0), Fraction(0)]
    gaps = []
    for (n, b, m, j), mode, (leaves, made, reuse) in parse(p, body):
        start = Fraction(j, m)
        if start < end[b]:
            raise ValueError("unexpected overlap or order", (n, b, m, j))
        if start != end[b]:
            gaps.append((b, str(end[b]), str(start)))
        end[b] = Fraction(j + 1, m)
        count[b].update({"bands": 1, "leaves": leaves, "made": made, "reused": reuse})
        count[b][mode] += 1
    for b, v in enumerate(count):
        if end[b] < 1:
            gaps.append((b, str(end[b]), "1"))
        print("n", p, "beta", b, *[f"{k}={x}" for k, x in sorted(v.items())])
    print("gaps", len(gaps), *gaps)
    if gaps and not partial:
        raise ValueError("incomplete partition")
    return gaps


def compare(p, body, fresh, *, subset=False):
    """Require all three lines of each record to agree, except for CPU time."""
    def triples(s):
        lines = s.splitlines()
        result = {}
        for i, (t, _, _) in enumerate(parse(p, s)):
            if t in result:
                raise ValueError("duplicate record", t)
            u, v, w = lines[3 * i : 3 * i + 3]
            result[t] = u, re.sub(r" cpu [0-9]+(?:\.[0-9]+)?$", "", v), w
        return result

    old, new = triples(body), triples(fresh)
    if not subset and list(old) != list(new):
        raise ValueError("replay has a different partition or order")
    for t in new:
        if old.get(t) != new[t]:
            raise ValueError("replay changed", t)
    print("matched records excluding cpu", len(new), "of", len(old))


def substitute23(body, alternative):
    """Replace exactly the 32 subdivisions of [185,186]/256, both parities."""
    expected = {(23, b, 4096, j) for b in (0, 1) for j in range(2960, 2976)}

    def records(text):
        lines = text.splitlines()
        for i, (t, mode, _) in enumerate(parse(23, text)):
            yield t, mode, "\n".join(lines[3 * i : 3 * i + 3]) + "\n"

    sub = {}
    for t, mode, row in records(alternative):
        if mode != "fine" or t not in expected or t in sub:
            raise ValueError("unexpected subdivision", t, mode)
        sub[t] = row
    if set(sub) != expected:
        raise ValueError("missing subdivision")
    new = "".join(sub.pop(t, row) for t, _, row in records(body))
    if sub or any(mode in BANK for _, mode, _ in parse(23, new)):
        raise ValueError("incomplete substitution")
    return new


def replay(p, modes, a):
    out = a.replay.resolve()
    out.mkdir(exist_ok=False, parents=True)
    if not modes:
        raise ValueError("nothing to replay")
    flags = [
        "-std=c++17",
        "-O3",
        "-D_GLIBCXX_ASSERTIONS",
        "-ffp-contract=off",
        "-Wall",
        "-Wextra",
    ]
    if not a.fast:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    if a.memo:
        flags += ["-DOFFSET_MEMO"]
    for mode in sorted(set(modes.values())):
        opts = ["-DOFFSET_BANK"] if mode in BANK else []
        if mode == "focus":
            opts.append("-DOFFSET_FOCUS")
        if mode in ("local", "boost"):
            opts.append("-DOFFSET_LOCAL")
        if mode == "boost":
            opts.append("-DOFFSET_BOOST")
        sp.run([a.cxx, *flags, *opts, SRC, "-o", out / mode], check=True)

    def task(t):
        mode = modes[t]
        f = out / name(t)
        args = [out / mode, *map(str, t), str(t[-1] + 1)]
        if mode != BASIC:
            args.append("240000")
        if mode in BANK:
            args.append(a.bank)
        with f.open("x") as fo, f.with_suffix(".err").open("x") as fe:
            sp.run(args, stdout=fo, stderr=fe, check=True)
        result = get_input(f, mode, p)
        if not result:
            raise ValueError("missing result", t)
        return f"mode {mode}\n{result[2]}\n"

    start = monotonic()
    ans = {}
    with ThreadPoolExecutor(a.jobs) as pool:
        # Start the largest bands first. Keep input order in the final table.
        order = sorted(modes, key=lambda t: a.cost.get(t, 0), reverse=True)
        jobs = {pool.submit(task, t): t for t in order}
        for i, f in enumerate(as_completed(jobs), 1):
            ans[jobs[f]] = f.result()
            if i % 10 == 0 or i == len(modes):
                print(
                    i, "/", len(modes), round(monotonic() - start, 1), "s", flush=True
                )
    result = "".join(ans[t] for t in modes)
    if not a.only:
        audit(p, result)
    (out / "offset.txt").write_text(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sides", type=int, choices=list(DIR))
    parser.add_argument("--table", type=Path)
    parser.add_argument("--compare", type=Path, help="fresh table with the same order")
    parser.add_argument("--subset", type=Path, help="check a selection of fresh records")
    parser.add_argument(
        "--add", nargs=2, metavar=("MODE", "RAW_DIRECTORY"), action="append"
    )
    parser.add_argument("--partial", action="store_true")
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--only", nargs="+", choices=MODES)
    parser.add_argument(
        "--run",
        action="append",
        nargs=4,
        metavar=("MODE", "BETA", "DEN", "INDEX"),
        help="calculate this band from scratch, without a previous table",
    )
    parser.add_argument("--bank", type=Path)
    parser.add_argument(
        "--no-bank23",
        action="store_true",
        help="audit the alternative 23-gon partition with no saved proposals",
    )
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    parser.add_argument("--fast", action="store_true")
    parser.add_argument(
        "--memo", action="store_true", help="cache repeated mesh transitions"
    )
    parser.add_argument("--jobs", type=int, default=1)
    a = parser.parse_args()
    a.cost = {}
    p = a.sides
    d = ROOT / "复核记录" / DIR[p]
    if a.no_bank23 and (p != 23 or a.run or a.add or a.table or a.partial):
        parser.error("--no-bank23 requires the full archived 23-gon partition")
    if a.add and not a.table:
        parser.error("Use a separate --table for new runs.")
    if not a.bank:
        a.bank = d / "内点清单.txt"
    if a.run:
        if not a.replay or a.add or a.table or a.only:
            parser.error("Use --run with --replay and no input table or filter.")
        modes = {}
        for mode, beta, den, index in a.run:
            b, m, j = map(int, (beta, den, index))
            if (
                mode not in MODES
                or b not in (0, 1)
                or not 0 <= j < m <= 2**21
                or m & (m - 1)
            ):
                parser.error("invalid band")
            modes[p, b, m, j] = mode
        a.only = True
        replay(p, modes, a)
        return
    table = a.table or d / "六阶实位移.txt"
    body = "".join(assemble(p, a.add)) if a.add else table.read_text()
    if a.no_bank23:
        body = substitute23(body, (d / "六阶细分复算.txt").read_text())
    audit(p, body, a.partial)
    if a.compare:
        compare(p, body, a.compare.read_text())
    if a.subset:
        compare(p, body, a.subset.read_text(), subset=True)
    if a.add:
        table.write_text(body)
    if a.replay:
        a.cost = {t: counts[0] for t, _, counts in parse(p, body)}
        modes = {
            t: mode for t, mode, _ in parse(p, body) if not a.only or mode in a.only
        }
        replay(p, modes, a)


if __name__ == "__main__":
    main()
