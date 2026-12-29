"""Continue the mixed cover beyond the first five stages.

Run with the output directory of derive.py as the positional argument.
The source verifier checks every group, row, digest and band transition.
A last stage with pending records deliberately reports an incomplete run.
"""

import argparse
import os
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
EXTRA = [
    # input stages 0..4 use the original replay settings
    ("endpoints", 32, 13, 0, 0, 0, 0, 6),
    ("axis", 256, 5, 4, 108, 480, 10, 2),
    ("deep", 128, 13, 0, 156, 950, 11, 3),
    ("strong", 256, 8, 0, 135, 730, 12, 1),
    ("edge", 512, 8, 4, 280, 1350, 14, 3),
    ("reach", 128, 12, 4, 300, 1300, 14, 1),
    ("fine", 256, 14, 8, 380, 1900, 16, 1),
    ("narrow", 1024, 18, 16, 450, 2400, 19, 1),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--resume", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    parser.add_argument("--fast", action="store_true")
    parser.add_argument("--last", type=int, default=4 + len(EXTRA))
    args = parser.parse_args()
    target = (args.base / "p23").resolve()
    sys.path.insert(0, str(target))
    import replay

    replay.require(
        Path(replay.__file__).resolve() == target / "replay.py", "wrong source"
    )
    replay.require(5 <= args.last <= len(EXTRA) + 4 and args.jobs > 0, "bad arguments")
    replay.require(
        int(args.resume.stem[5:]) >= 4, "run the baseline through stage4 first"
    )
    replay.PLAN[5:] = [t[1:] for t in EXTRA]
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
    with TemporaryDirectory(prefix="p23-advance-") as tmp:
        bins = {}
        from focus import build

        focused = build(target, Path(tmp) / "focus")
        for name in sorted({t[0] for t in EXTRA[: args.last - 4]}):
            exe = Path(tmp) / name
            include = target if name in ("axis", "endpoints") else focused
            sp.run(
                [args.cxx, *opts, "-I", include, ROOT / (name + ".cpp"), "-o", exe],
                check=True,
            )
            bins[name] = exe
        executables = [bins[EXTRA[0][0]]] * 5 + [
            bins[t[0]] for t in EXTRA[: args.last - 4]
        ]
        args.out.mkdir(parents=True, exist_ok=False)
        replay.cover(executables, args.out, args.jobs, False, args.last, args.resume)


if __name__ == "__main__":
    main()
