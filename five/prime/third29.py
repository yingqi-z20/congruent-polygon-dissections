"""Audit the 29-gon order-three cover. Does not repeat the geometric search."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2] / "复核记录" / "二十九边形"
CROP = ROOT / "裁剪分带"


def need(test, *info):
    if not test:
        raise ValueError(info)


def parse(text, m, j):
    first, second = text.splitlines()
    match = re.fullmatch(
        rf"n=29 v={j}/{m} boxes (\d+)\s+certificates (\d+)\s+cpu [0-9.]+", first
    )
    need(match and re.fullmatch(r"(?:\s*\d+:\d+/\d+)+\s*", second), m, j, first)
    n, c = map(int, match.groups())
    cells = [tuple(map(int, a)) for a in re.findall(r"(\d+):(\d+)/(\d+)", second)]
    need(
        n > 0 and c == sum(t[1] for t in cells) and all(x <= y for _, x, y in cells),
        m,
        j,
    )
    need(len({a for a, _, _ in cells}) == len(cells), m, j)
    return n, c


def main():
    source = (ROOT / "三阶十三段.txt").read_text().splitlines()
    first = list(range(16))
    for k in (1, 2, 15):
        first.remove(k)
    need(len(source) == len(first) * 2, "lattice rows")
    status = (ROOT / "三阶格点.log").read_text().splitlines()
    old = {}
    for i, j in enumerate(first):
        old[j] = parse("\n".join(source[2 * i : 2 * i + 2]), 16, j)
    old[15] = parse((ROOT / "三阶末段.txt").read_text(), 16, 15)
    for j, (n, c) in old.items():
        need(f"passed {j} {n} {c}" in status, j, n, c)
    for j in (1, 2):
        need(any(s.startswith(f"failed {j} ") for s in status), j)
    fine = {}
    for a in (16, 32, 240):
        lines = (CROP / f"{a}-{a + 15}.log").read_text().splitlines()
        boxes = certs = 0
        for j in range(a, a + 16):
            n, c = parse((CROP / f"{j}.txt").read_text(), 256, j)
            need(f"passed {j} {n} {c}" in lines, j, n, c)
            fine[j] = (n, c)
            boxes += n
            certs += c
        need(f"order-three bands 16 boxes {boxes} certificates {certs}" in lines, a)
        print("crop", a, a + 15, boxes, certs)
    need(
        (ROOT / "裁剪十五段.txt").read_text()
        == "".join((CROP / f"{j}.txt").read_text() for j in range(240, 255)),
        "snapshot",
    )
    for alt in (False, True):
        cover = []
        for j, result in old.items():
            if j != 15 or not alt:
                cover.append((16 * j, 16 * j + 16, *result))
        for j, result in fine.items():
            if j < 240 or alt:
                cover.append((j, j + 1, *result))
        end = boxes = certs = 0
        for l, r, n, c in sorted(cover):
            need(l == end and l < r, l, r, end)
            end = r
            boxes += n
            certs += c
        need(end == 256, end)
        print(
            "last",
            "crop" if alt else "lattice",
            "bands",
            len(cover),
            "boxes",
            boxes,
            "certificates",
            certs,
            "covered",
            end,
            "/ 256",
        )


if __name__ == "__main__":
    main()
