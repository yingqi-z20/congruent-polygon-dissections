"""Recompute selected offset and AP bands on a finer initial partition."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import subprocess as sp
from time import monotonic

from offset import check
from ap.run import header

ROOT = Path(__file__).resolve().parent


def cases(name):
    if name == "offset23":
        # For both beta the parent union is [185/256,186/256].
        return [(23, b, 4096, j) for j in range(185 * 16, 186 * 16) for b in (0, 1)]
    if name == "ap29":
        return [(75, 31, 0, j, 256) for j in range(7 * 16, 8 * 16)]
    if name == "tangent29":
        return [(75, 31, 0, j, 4096) for j in range(123 * 16, 124 * 16)]
    if name == "small29":
        return [(18, 5, 0, j, 256) for j in range(8 * 16, 9 * 16)]
    raise ValueError(name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("name", choices=["offset23", "ap29", "tangent29", "small29"])
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--fast", action="store_true")
    p.add_argument("--limit", type=int, default=240000)
    p.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    a = p.parse_args()
    offset = a.name.startswith("offset")
    d = a.out.resolve()
    d.mkdir(parents=True, exist_ok=False)
    tasks = cases(a.name)
    exe = d / "checker"
    flags = [
        "-std=c++17",
        "-O3",
        "-ffp-contract=off",
        "-D_GLIBCXX_ASSERTIONS",
        "-Wall",
        "-Wextra",
    ]
    if not a.fast:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    if offset:
        src = ROOT.parent / "offset" / "cover.cpp"
    else:
        src = ROOT / "ap" / "subband.cpp"
        if a.name in ("tangent29", "small29"):
            src = ROOT / "ap" / "prog.cpp"
            flags.append("-DAP_TANGENT_SUBBAND")
        (d / "common.hpp").write_text(header())
        flags += ["-I", str(d), "-DAP_SIDES=29"]
    sp.run([a.cxx, *flags, src, "-o", exe], check=True)

    def work(t):
        out = d / ("-".join(map(str, t)) + ".txt")
        err = out.with_suffix(".err")
        ext = [t[-1] + 1, a.limit] if offset else []
        with out.open("x") as fo, err.open("x") as fe:
            z = sp.run([exe, *map(str, (*t, *ext))], stdout=fo, stderr=fe)
        if z.returncode or not out.stat().st_size:
            return False
        if offset:
            check(t, out.read_text(), err.read_text())
        elif err.stat().st_size:
            return False
        return True

    t0 = monotonic()
    bad = []
    with ThreadPoolExecutor(a.jobs) as pool:
        futures = {pool.submit(work, t): t for t in tasks}
        for f in as_completed(futures):
            t = futures[f]
            if f.result():
                print("passed", t, round(monotonic() - t0, 2), flush=True)
            else:
                print("failed", t, round(monotonic() - t0, 2), flush=True)
                bad.append(t)
    if bad:
        raise RuntimeError(bad)
    print("complete", a.name, len(tasks))


if __name__ == "__main__":
    main()
