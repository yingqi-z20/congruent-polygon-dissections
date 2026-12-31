"""Continue the 29-gon mixed test with a separate endpoint pass at level 2.

The baseline is unchanged through level 1. Use a directory made by derive.py.
Stage 2 expands *all* families exactly as replay.py does. A partial run
exits nonzero after writing a valid checkpoint with remaining regions.
"""

import argparse
import os
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

import focus

EXTRA = [
    # Pass, scale, lattice radius, boundary samples, nodes, logic budget, gap radius, batch
    ("filter", 32, 10, 0, 0, 0, 0, 36),
    ("strong", 32, 4, 4, 60, 290, 8, 9),
    ("joint", 64, 6, 0, 108, 560, 10, 3),
    ("front", 64, 6, 2, 460, 880, 11, 3),
    ("front", 128, 8, 4, 560, 1350, 13, 2),
    ("front", 256, 9, 4, 850, 1750, 15, 1),
    ("images", 512, 10, 4, 1000, 2300, 16, 1),
    ("images", 1024, 10, 4, 900, 3400, 16, 1),
    ("wind", 2048, 11, 4, 940, 3600, 16, 1),
    ("wind", 4096, 14, 6, 1250, 5000, 23, 1),
    ("conflict", 8192, 15, 6, 1200, 5000, 23, 1),
    ("ratio", 16384, 17, 6, 1400, 9000, 24, 1),
    ("ratio", 32768, 18, 6, 1150, 6800, 24, 1),
    ("transfer", 8192, 9, 3, 1250, 4200, 23, 1),
    ("weight", 16384, 10, 3, 1500, 5000, 23, 1),
    ("quarter", 16384, 10, 3, 1500, 5000, 23, 1),
    ("charts", 16384, 9, 2, 1000, 2500, 23, 1),
]
COMMON = [
    "P19_DRIFT",
    "P19_AXIS",
    "P19_REDUCE",
    "SIDES",
    "FLEXIBLE",
    "UNPROJECT",
    "P29_FORBID",
]
FLAGS = {
    "filter": [],
    "strong": COMMON,
    "joint": COMMON + ["JOINT_NORMALS"],
    "front": COMMON + ["JOINT_NORMALS", "CHECK_FRONTIER", "SPIN"],
    "images": COMMON + ["JOINT_NORMALS", "CHECK_FRONTIER", "SPIN", "AXIS_IMAGES"],
    "wind": COMMON + ["JOINT_NORMALS", "CHECK_FRONTIER", "SPIN", "AXIS_IMAGES", "END_WINDING"],
}
FLAGS["conflict"] = FLAGS["wind"] + ["DOUBLE_POINT"]
FLAGS["ratio"] = FLAGS["conflict"] + ["CYCLE_RATIO"]
FLAGS["transfer"] = FLAGS["ratio"] + ["FORCED_PATH"]
FLAGS["weight"] = FLAGS["transfer"] + ["VERTEX_WEIGHT"]
FLAGS["quarter"] = FLAGS["weight"] + ["OUTER_WINDING", "QUARTER"]
FLAGS["charts"] = FLAGS["quarter"] + ["SMALL_CHARTS"]


def verify_paths(compiler, opts, out):
    """Verify both path tables from the adjacent row equations before use."""
    here = Path(__file__).resolve().parent
    folder = here.parents[1] / "复核记录/二十九边形"
    exe = out / "check_frontier"
    sp.run([compiler, *opts, here / "check_frontier.cpp", "-o", exe], check=True)
    for gap, name in enumerate(("外沿闭路", "外沿奇标")):
        with (folder / f"{name}.txt").open() as source:
            print("checking labels, gap", gap, flush=True)
            sp.run([exe, str(gap)], stdin=source, check=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("base", type=Path)
    ap.add_argument("--resume", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--fast", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--last", type=int, default=1 + len(EXTRA))
    ap.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    args = ap.parse_args()
    target = (args.base / "p29").resolve()
    sys.path.insert(0, str(target))
    import replay

    replay.require(
        Path(replay.__file__).resolve() == target / "replay.py", "wrong source"
    )
    replay.require(2 <= args.last <= len(EXTRA) + 1 and args.jobs > 0, "bad arguments")
    replay.PLAN[2:] = [t[1:] for t in EXTRA]
    opts = [
        "-O3",
        "-std=c++17",
        "-ffp-contract=off",
        "-Wall",
        "-Wextra",
        "-D_GLIBCXX_ASSERTIONS",
    ]
    if not args.fast:
        opts += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    with TemporaryDirectory(prefix="p29-extra-") as tmp:
        out = Path(tmp)
        files = focus.build(target, out / "focus")
        first = int(args.resume.stem[5:]) + 1 if args.resume else 2
        replay.require(2 <= first <= args.last, "resume with a supported checkpoint")
        chosen = EXTRA[first - 2 : args.last - 1]
        if any("VERTEX_WEIGHT" in FLAGS[t[0]] for t in chosen):
            import weights
            weights.generate(files, args.cxx, opts)
        if any("QUARTER" in FLAGS[t[0]] for t in chosen):
            import quarter
            quarter.generate(files)
        if any("SMALL_CHARTS" in FLAGS[t[0]] for t in chosen):
            import charts
            charts.generate(files, args.cxx, opts, args.jobs)
        if any("CHECK_FRONTIER" in FLAGS[t[0]] for t in chosen):
            verify_paths(args.cxx, opts, out)
        bins = {}
        for name in sorted({t[0] for t in chosen}):
            exe = out / ("p29-" + name)
            source = files / ("filter.cpp" if name == "filter" else "fast.cpp")
            sp.run(
                [args.cxx, *opts, *["-D" + k for k in FLAGS[name]], source, "-o", exe],
                check=True,
            )
            bins[name] = exe
        base = bins[chosen[0][0]]
        if not args.resume:
            base = out / "baseline"
            sp.run([args.cxx, *opts, target / "fast.cpp", "-o", base], check=True)
        args.out.mkdir(parents=True, exist_ok=False)
        replay.cover(
            [base] * first + [bins[t[0]] for t in chosen],
            args.out,
            args.jobs,
            False,
            args.last,
            args.resume,
        )


if __name__ == "__main__":
    main()
