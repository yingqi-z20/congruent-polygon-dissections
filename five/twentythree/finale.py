"""Build and check the final 23-gon charts before using any of them."""

from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import subprocess as sp

from derive import changed
from integral import RECORDS

ROOT = Path(__file__).resolve().parent

# J, A, B, 2t, 2G, radius, ell (0 is unrestricted), small x only.
CHARTS = [
    (0, 5, 10, 0, 7, 5, 12, 0),
    (0, 5, 10, 2, 7, 5, 12, 1),
    (0, 5, 10, 4, 7, 5, 12, 0),
    (0, 4, 7, -4, 10, 5, 0, 0),
    (0, 1, 12, 2, 14, 7, 12, 1),
    (0, 1, 12, 0, 14, 5, 12, 0),
    (0, 1, 13, 4, 10, 7, 0, 0),
    (1, 5, 10, 3, 6, 5, 0, 0),
    (1, 5, 10, 1, 6, 5, 0, 0),
    (2, 10, 10, 23, 8, 5, 13, 0),
    (2, 4, 7, -5, 8, 5, 0, 0),
    (2, 3, 8, -3, 9, 5, 0, 0),
    (2, 4, 7, -3, 8, 5, 0, 0),
]


def cases():
    for j, a, b, t, g, radius, e, small in CHARTS:
        for ell in (e, -e) if e else (0,):
            n, m = 2048, 1024 if j == 1 or a == 3 else 2048
            r = 6 if (j, a, b, t, ell) == (0, 1, 12, 2, -12) else radius
            data = (j, a, b, t, n, m, g, ell)
            tasks = []
            for sign in (-1, 1) if small else (0,):
                center = small and ell == 12 and a == 1
                parts = product((-1, 1), (-1, 1), (1, 0)) if center else [(0, 0, 0)]
                tasks.extend((r, *data, sign, *piece) for piece in parts)
            yield (*data, small), tasks


def build(dst, cxx, opts, jobs):
    penta = (ROOT.parent / "nineteen/penta.hpp").read_text()
    (dst / "penta.hpp").write_text(changed(penta, (" <= 80", " <= 640")))
    exe = dst.parent / "tangent"
    sp.run([cxx, *opts, "-I", dst, ROOT / "tangent.cpp", "-o", exe], check=True)

    def run(args):
        proc = sp.run([exe, *map(str, args)], check=True, stdout=sp.PIPE, text=True)
        row = tuple(map(int, proc.stdout.split()))
        if len(row) != len(args) + 5 or row[:-5] != args or row[-1]:
            raise RuntimeError(("missing proof for tangent chart", args))
        return row

    charts = list(cases())
    with ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(run, (t for _, tasks in charts for t in tasks)))
    print("r J A B 2t n m 2G ell Y signC signT inner nodes queries maxv over open")
    for row in results:
        print(*row)
    print("verified charts", len(charts), "parts", len(results), flush=True)

    with (dst / "charts.inc").open("x") as f:
        for data, _ in charts:
            print("{" + ",".join(map(str, data)) + "},", file=f)

    p = dst / "orbit.hpp"
    p.write_text(
        changed(
            p.read_text(),
            (
                "struct Cover {",
                '#include "charts.hpp"\nstruct Cover {\n    bool outside = false;',
            ),
            (
                "        ck(Arc::region==nullptr);",
                """        ck(Arc::region==nullptr);
        int match = chart(M,V,t,G);
        if (match == 2) return false;
        outside = (match == 1);""",
            ),
            (
                "        if (!setup(p, c))",
                """        if (outside && !p.clip({0,-U,0,-U/1024}))return false;
        if (!setup(p, c))""",
            ),
        )
    )
    p = dst / "sweep.cpp"
    p.write_text(
        changed(
            p.read_text(),
            ("vector<Ray>{{3, 3, -2}", "vector<Ray>{{24,0,-23},{3, 3, -2}"),
        )
    )
    return dst


def paths():
    return [RECORDS / "积分权重.txt", RECORDS / "积分补表.txt"]
