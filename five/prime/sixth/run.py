"""Finite verification of compact regions. A band with open boxes is incomplete."""

import argparse, subprocess, re, concurrent.futures, time
from pathlib import Path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("program")
    ap.add_argument("out", type=Path)
    ap.add_argument("--beta", type=int, default=2)
    ap.add_argument("--den", type=int, default=1024)
    ap.add_argument("--depth", type=int, default=12)
    ap.add_argument("--size", type=int, default=1)
    ap.add_argument("--mode", type=int, default=1)
    ap.add_argument("--parts", type=int, default=256)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--first", type=int, default=0)
    ap.add_argument("--stop", type=int)
    opt = ap.parse_args()
    out = opt.out
    out.mkdir(exist_ok=False)
    start = time.monotonic()
    keys = ["nodes", "ignored", "searches", "attempts", "made", "depth", "open"]

    def worker(j):
        p = subprocess.run(
            [
                opt.program,
                *map(
                    str,
                    [opt.beta, opt.den, opt.depth, opt.size, opt.mode, opt.parts, j],
                ),
            ],
            capture_output=True,
            text=True,
        )
        (out / f"{j}.log").write_text(p.stderr)
        if p.stdout:
            (out / f"{j}.txt").write_text(p.stdout)
        rx = re.fullmatch(
            " ".join(k + r" (\d+)" for k in keys) + r" cpu \d+\.\d+s\s*", p.stderr
        )
        if not rx or p.returncode != int(int(rx.group(7)) > 0):
            raise ValueError((j, p.returncode, p.stderr[-1000:]))
        return j, list(map(int, rx.groups()))

    idx = list(range(opt.first, opt.parts if opt.stop is None else opt.stop))
    assert idx and 0 <= min(idx) <= max(idx) < opt.parts
    print(opt, flush=True)
    got = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        fs = [pool.submit(worker, j) for j in idx]
        for f in concurrent.futures.as_completed(fs):
            j, r = f.result()
            got[j] = r
            if len(got) % 8 == 0 or len(got) == len(idx):
                print(
                    len(got),
                    "/",
                    len(idx),
                    "%.1fs" % (time.monotonic() - start),
                    "open",
                    sum(t[-1] for t in got.values()),
                    flush=True,
                )
    with (out / "bands.txt").open("w") as file:
        print(
            "beta den depth size mode parts",
            opt.beta,
            opt.den,
            opt.depth,
            opt.size,
            opt.mode,
            opt.parts,
            file=file,
        )
        print("band", *keys, file=file)
        for j in idx:
            print(j, *got[j], file=file)
        counts = [
            (max if v == "depth" else sum)(t[i] for t in got.values())
            for i, v in enumerate(keys)
        ]
        print("total", *counts, file=file)
        print("total", *counts)
    if counts[-1]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
