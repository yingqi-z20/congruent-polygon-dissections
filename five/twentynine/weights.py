"""Check each set of angular certificates and emit exactly its boxes."""

from pathlib import Path
import subprocess as sp

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent / "prime" / "mixed"
ARC = ROOT.parents[1] / "复核记录" / "二十九边形"
S = 1 << 20


def box(row, mode):
    if row[0] != 29:
        raise ValueError("incorrect polygon")
    if mode:
        if len(row) < 15 or len(row) != 15 + 3 * row[12]:
            raise ValueError("invalid harmonic")
        return (1, -1, *row[1:12])
    if len(row) != 14 + 29:
        raise ValueError("invalid vertex weight")
    _, a, b, t, ell, e, da, db, dt, *rest = row
    return (
        0,
        e,
        ell,
        a * S - da,
        a * S + da,
        b * S - db,
        b * S + db,
        t * (S // 2) - dt,
        t * (S // 2) + dt,
        *rest[:4],
    )


def read(lines, tool, mode):
    rows = [tuple(map(int, line.split())) for line in lines]
    out = [box(row, mode) for row in rows]
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    sp.run([tool], input=data, text=True, check=True)
    return out


def generate(dest, cxx, opts, sources=None):
    if sources is None:
        sources = [(0, ARC / "顶点方向权重.txt"), (1, ARC / "整圆权重.txt")]
    records = []
    for mode, path in sources:
        name = "finite" if mode else "vertex"
        tool = dest / name
        if not tool.exists():
            sp.run([cxx, *opts, SOURCE / (name + ".cpp"), "-o", tool], check=True)
        records.extend(read(path.read_text("ascii").splitlines(), tool, mode))
    with (dest / "weights.inc").open("w") as stream:
        for r in records:
            print("{" + ",".join(map(str, r)) + "},", file=stream)
    print("verified boxes", len(records), flush=True)


if __name__ == "__main__":
    from tempfile import TemporaryDirectory
    import os

    with TemporaryDirectory() as tmp:
        generate(
            Path(tmp),
            os.environ.get("CXX", "c++"),
            [
                "-std=c++17",
                "-O3",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
            ],
        )
