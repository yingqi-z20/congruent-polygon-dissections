"""Check full-circle weights and pass contained rectangles to the orbit verifier."""

from collections import defaultdict
from pathlib import Path
from shutil import copytree, copyfile
import subprocess as sp
from derive import changed

ROOT = Path(__file__).resolve().parent
RECORDS = ROOT.parents[1] / "复核记录" / "二十三边形"


def require(b):
    if not b:
        raise ValueError("invalid harmonic cover")


def rectangles(boxes):
    # Closed rectangles. For each consecutive range of q cells accumulate
    # exactly the common covered y cells, then emit maximal runs.
    xs = sorted({x for box in boxes for x in box[:2]})
    ys = sorted({y for box in boxes for y in box[2:]})
    cells = [set() for _ in xs[:-1]]
    for a, b, c, d in boxes:
        require(a < b and c < d)
        for j in range(xs.index(a), xs.index(b)):
            cells[j].update(range(ys.index(c), ys.index(d)))
    for i, col in enumerate(cells):
        live = col.copy()
        for j in range(i, len(cells)):
            live.intersection_update(cells[j])
            if not live:
                break
            for k in live:
                if k - 1 in live:
                    continue
                r = k + 1
                while r in live:
                    r += 1
                if any(
                    0 <= z < len(cells) and all(v in cells[z] for v in range(k, r))
                    for z in (i - 1, j + 1)
                ):
                    continue
                require(
                    all(v in cells[z] for z in range(i, j + 1) for v in range(k, r))
                )
                yield xs[i], xs[j + 1], ys[k], ys[r]


def table(paths, exe, dest):
    groups = defaultdict(list)
    for path in paths:
        text = path.read_text("ascii")
        canonical = []
        for row in text.splitlines():
            z = list(map(int, row.split()))
            require(z[0] == 23 and len(z) == 15 + 3 * z[12])
            canonical.append(" ".join(map(str, z)))
            groups[tuple(z[1:8])].append(z[8:12])
        sp.run([exe], input="\n".join(canonical) + "\n", text=True, check=True)
    with dest.open("w") as f:
        for prefix, boxes in sorted(groups.items()):
            for t in sorted(rectangles(boxes)):
                print("{" + ",".join(map(str, prefix + t)) + "},", file=f)


def build(source, out, cxx, opts, paths=None):
    dst = out / "p23"
    copytree(source, dst)
    copytree(source.parent / "seventeen", out / "seventeen")
    exe = out / "finite"
    sp.run([cxx, *opts, ROOT.parent / "prime/mixed/finite.cpp", "-o", exe], check=True)
    table(paths or [RECORDS / "积分权重.txt"], exe, dst / "directions.inc")
    copyfile(ROOT / "integral.hpp", dst / "integral.hpp")
    p = dst / "orbit.hpp"
    p.write_text(
        changed(
            p.read_text(),
            (
                "struct Cover {",
                '#include "integral.hpp"\nstruct Cover {\n    Harmonic weights;',
            ),
            ("        h.t = t;", "        h.t = t;\n        weights.init(M,V,t,G);"),
            (
                "        int done = 0;\n        if (last >= 0)",
                """        int done = 0;
        if (weights.exclude(p,center,h.radial,best)) {
            if (best.v.empty()) return false;
            if (best.v.size()<=2) done=1;
        }
        if (!done && last >= 0)""",
            ),
        )
    )
    return dst
