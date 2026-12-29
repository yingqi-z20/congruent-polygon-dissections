"""Split the cyclic test by order. Run from anywhere with a C++17 compiler."""
from pathlib import Path
import argparse
import concurrent.futures as cf
import os
import subprocess as sp
import tempfile

here = Path(__file__).resolve().parent
arg = argparse.ArgumentParser()
arg.add_argument("--first", type=int, default=45)
arg.add_argument("--last", type=int, default=720)
arg.add_argument("--p0", type=int, default=23)
arg.add_argument("--jobs", type=int, default=4)
arg.add_argument("--san", action="store_true")
opt = arg.parse_args()
with tempfile.TemporaryDirectory() as path:
    exe = Path(path) / "finite"
    flags = ["-O3", "-std=c++17", "-Wall", "-Wextra"]
    if opt.san:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all", "-D_GLIBCXX_ASSERTIONS"]
    sp.run([os.environ.get("CXX", "c++"), *flags, here / "finite.cpp", "-o", exe], check=True)
    def check(h):
        chunk = [h, min(h + 8, opt.last), opt.p0]
        x = sp.run([exe, *map(str, chunk)], capture_output=True, text=True)
        if x.stderr or x.returncode not in (0, 1):
            raise RuntimeError((h, x.returncode, x.stderr))
        return x.returncode, x.stdout
    failed = 0
    with cf.ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        for rc, data in pool.map(check, range(opt.first, opt.last + 1, 9)):
            print(data, end="", flush=True)
            failed |= rc
    raise SystemExit(failed)
