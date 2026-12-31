"""Independent checks for the added 29-gon mixed tests, not a full cover."""

import argparse
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

import advance
import derive
import focus
import groups

HERE = Path(__file__).resolve().parent
SAVED = HERE.parents[1] / "复核记录/二十九边形"


def check(tmp, args):
    derive.build(tmp / "base")
    inc = focus.build(tmp / "base/p29", tmp / "extra")
    opts = [
        args.cxx,
        "-std=c++17",
        "-O3",
        "-ffp-contract=off",
        "-D_GLIBCXX_ASSERTIONS",
        "-I",
        inc,
    ]
    if not args.fast:
        opts += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]

    def build(source, *flags):
        dest = tmp / source.stem
        sp.run([*opts, *flags, source, "-o", dest], check=True)
        return dest

    def test(cmd, data, name):
        actual = sp.check_output(cmd, input=data, text=True)
        print(name, actual.strip(), flush=True)
        if actual != (SAVED / f"{name}.txt").read_text():
            raise ValueError(f"{name} differs from the archived cross-check")

    if args.rebuild:
        gen = build(HERE.parent / "prime/mixed/frontier.cpp")
        pairs = "".join(
            f"{a} {b}\n" for a in range(1, 15) for b in range(a + 1, 29 - a)
        )
    verify = build(HERE / "check_frontier.cpp")
    for gap, name, result in [
        (0, "外沿闭路", "外沿核验"),
        (1, "外沿奇标", "外沿奇标核验"),
    ]:
        recorded = (SAVED / f"{name}.txt").read_text()
        if args.rebuild:
            actual = sp.check_output([gen, "29", "8", str(gap)], input=pairs, text=True)
            if recorded != actual:
                raise ValueError(f"{name} not reproduced")
        test([verify, str(gap)], recorded, result)

    data = "".join(
        " ".join(map(str, [*key, len(x), len(y), *x, *y])) + "\n"
        for key, subsets in groups.choices().items()
        for x, y in sorted(subsets)
    )
    test([build(HERE / "check_pairs.cpp")], data, "法向备选")
    test([build(HERE / "check_rays.cpp")], "", "射线对照")
    test([build(HERE / "check_spin.cpp")], "", "双点对照")
    test([build(HERE / "check_images.cpp")], "", "逐份射线")
    test([build(HERE / "check_collision.cpp")], "", "双内点对照")
    test([build(HERE / "check_forced.cpp")], "", "内点传递对照")
    driver = build(inc / "fast.cpp", *["-D" + s for s in advance.FLAGS["front"]])
    cmd = [driver, "0", "13", "64", "6", "2", "1250", "900", "1", "1", "10", "resume"]
    actual = sp.check_output(cmd, input=(SAVED / "外沿样例.txt").read_text(), text=True)
    print("外沿样例", actual.strip(), flush=True)
    # The time is machine dependent. Floating point trial directions may
    # affect branch order. Only require an actual complete elimination.
    if " jobs 1 domains 1 " not in actual or " open 0 cpu " not in actual:
        raise ValueError("sample not covered")
    old = [driver, "0", "13", "128", "8", "4", "560", "1350", "1", "0", "13", "resume"]
    sample = (SAVED / "斜率样例.txt").read_text()
    baseline = sp.run(old, input=sample, text=True, capture_output=True)
    print("斜率样例 原检验", baseline.stdout.splitlines()[-1], flush=True)
    if baseline.returncode not in (0, 1) or baseline.stderr:
        raise ValueError("baseline test failed")
    new = build(inc / "fast.cpp", *["-D" + s for s in advance.FLAGS["images"]])
    actual = sp.check_output([new, *old[1:]], input=sample, text=True)
    print("斜率样例 逐份检验", actual.strip(), flush=True)
    if " jobs 1 domains 1 " not in actual or " open 0 cpu " not in actual:
        raise ValueError("axis sample not covered")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    ap.add_argument("--fast", action="store_true")
    ap.add_argument(
        "--rebuild", action="store_true", help="regenerate both path tables"
    )
    args = ap.parse_args()
    with TemporaryDirectory(prefix="p29-verify-") as folder:
        check(Path(folder), args)
