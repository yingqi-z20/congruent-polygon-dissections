"""Recompute the disjoint AP partition for p=29, including the two hand lemmas."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import os
import subprocess as sp
from time import monotonic

from partition import audit, row
from run import HERE, header, tests


def cases():
    for h, s, b, j in tests(29):
        token = (h, s, b, j)
        if token == (75, 31, 0, 7):
            for k in range(112, 128):
                yield "three" if k == 123 else "large", (h, s, b, k, 256)
        elif token == (18, 5, 0, 8):
            for k in range(128, 144):
                yield "integral" if k == 141 else "small", (h, s, b, k, 256)
        else:
            yield "base", token


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--only", choices=["integral", "large", "small", "redo"])
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    parser.add_argument("--fast", action="store_true")
    a = parser.parse_args()
    todo = list(cases())
    if a.only == "redo":
        todo = [
            (name, t)
            for name, t in todo
            if name != "base" or t in {(9, 4, 0, 7), (24, 11, 0, 7), (24, 11, 1, 7)}
        ]
    elif a.only:
        todo = [(name, t) for name, t in todo if name == a.only]
    d = a.out.resolve()
    d.mkdir(exist_ok=False, parents=True)
    (d / "common.hpp").write_text(header())
    flags = [
        "-std=c++17",
        "-O3",
        "-ffp-contract=off",
        "-Wall",
        "-Wextra",
        "-D_GLIBCXX_ASSERTIONS",
        "-DAP_SIDES=29",
        "-I",
        d,
    ]
    if not a.fast:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    for name in sorted({name for name, _ in todo} - {"three"}):
        opts = []
        if name in ("small", "integral"):
            opts.append("-DAP_TANGENT_SUBBAND")
        if name == "integral":
            opts.append("-DAP_HARMONIC")
        source = HERE / ("subband.cpp" if name == "large" else "prog.cpp")
        sp.run([a.cxx, *flags, *opts, source, "-o", d / name], check=True)

    def verify(name, t):
        f = d / ("-".join(map(str, t)) + ".txt")
        err = f.with_suffix(".err")
        if name == "three":
            f.write_text("n=29 h=75 step=31 beta=0 v=123/256 three\n")
        else:
            with f.open("x") as fo, err.open("x") as fe:
                sp.run([d / name, *map(str, t)], stdout=fo, stderr=fe, check=True)
            if err.stat().st_size:
                raise ValueError(err)
        line = f.read_text().rstrip("\n")
        group, lo, hi, _ = row(line)
        m = 16 if len(t) == 4 else t[4]
        if group != t[:3] or m * lo != t[3] or m * hi != t[3] + 1:
            raise ValueError(f)
        return line

    start = monotonic()
    out = {}
    with ThreadPoolExecutor(a.jobs) as pool:
        jobs = {pool.submit(verify, name, t): t for name, t in todo}
        for i, future in enumerate(as_completed(jobs), 1):
            out[jobs[future]] = future.result()
            if i % 50 == 0 or i == len(todo):
                print(i, "/", len(todo), round(monotonic() - start, 1), "s", flush=True)
    result = [out[t] for _, t in todo]
    if not a.only:
        audit(result)
    (d / "bands.txt").write_text("\n".join(result) + "\n")


if __name__ == "__main__":
    main()
