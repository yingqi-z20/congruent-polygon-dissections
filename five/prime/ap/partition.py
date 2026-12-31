"""Join exact AP subbands and analytic bands. Only checks coverage and counters."""

import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re

from check_three import check
from projection import run as check_integral
from run import tests

P = 29
RX = re.compile(
    r"n=(\d+) h=(\d+) step=(\d+) beta=(\d+) v=(\d+)/(\d+)"
    r"(?: boxes=(\d+) certificates=(\d+)((?: \d+:\d+/\d+)+)| three)"
)


def row(text):
    m = RX.fullmatch(text)
    if not m:
        raise ValueError(text)
    p, h, s, b, k, d = map(int, m.groups()[:6])
    if p != P or not (16 <= d <= 2**22 and not d & (d - 1) and 0 <= k < d):
        raise ValueError(text)
    lo, hi = Fraction(k, d), Fraction(k + 1, d)
    if m[7] is None:
        if not all(check(p, h, s, b, lo, hi, side) for side in [0, 1]):
            raise ValueError(text)
        counts = [0, 0, 0, 1]
    else:
        boxes, made = map(int, m.groups()[6:8])
        numbers = [tuple(map(int, g)) for g in re.findall(r"(\d+):(\d+)/(\d+)", m[9])]
        if (
            min(boxes, made) <= 0
            or any(a > z or i > 11 for i, a, z in numbers)
            or len({i for i, _, _ in numbers}) != len(numbers)
            or sum(a for _, a, _ in numbers) != made
        ):
            raise ValueError(text)
        if any(i == 11 for i, _, _ in numbers):
            if (h, s, b) != (18, 5, 0) or not Fraction(141, 256) <= lo < hi <= Fraction(
                142, 256
            ):
                raise ValueError(text)
            check_integral()
        counts = [1, boxes, made, 0]
    return (h, s, b), lo, hi, counts


def audit(lines, allow_gaps=False):
    if not __debug__:
        raise ValueError("Run without -O")
    data = {t[:3]: [] for t in tests(P)}
    counts = Counter()
    for line in lines:
        key, lo, hi, vals = row(line)
        data[key].append((lo, hi))
        counts.update(dict(zip(("bands", "boxes", "certificates", "three"), vals)))
    gaps = []
    for key, segments in data.items():
        end = Fraction(0)
        for a, b in sorted(segments):
            if a < end:
                raise ValueError("overlap", key, a, end)
            if a > end:
                gaps.append((key, str(end), str(a)))
            end = b
        if end != 1:
            gaps.append((key, str(end), "1"))
    print("groups", len(data), *[f"{a}={v}" for a, v in sorted(counts.items())])
    print("gaps", len(gaps), *gaps)
    if gaps and not allow_gaps:
        raise ValueError("incomplete")
    return gaps


def gather(src, extra):
    raw = src / "vap23/check29/raw"
    redo = src / "vap29fine/extended/first"
    d = src / "sub30"

    def read(folder, t, m=16):
        f = folder / ("-".join(map(str, t)) + ".txt")
        if not f.is_file() or not f.stat().st_size:
            return
        if f.with_suffix(".err").read_text():
            raise ValueError(f)
        line = f.read_text().rstrip("\n")
        k, a, b, _ = row(line)
        if k != t[:3] or a != Fraction(t[3], m) or b != Fraction(t[3] + 1, m):
            raise ValueError(f)
        return line

    for t in tests(P):
        if t in {(9, 4, 0, 7), (24, 11, 0, 7), (24, 11, 1, 7)}:
            line = read(redo, t)
        elif t in {(75, 31, 0, 7), (18, 5, 0, 8)}:
            line = None
            if t[0] == 18:
                line = read(d, t)
            if not line:
                for k in range(t[3] * 16, (t[3] + 1) * 16):
                    if t[0] == 75 and k == 123:
                        yield f"n=29 h=75 step=31 beta=0 v={k}/256 three"
                    else:
                        folder = d / ("ap29" if t[0] == 75 else "small29")
                        sub = read(folder, (*t[:3], k, 256), 256)
                        if sub:
                            yield sub
        else:
            line = read(raw, t)
        if line:
            yield line
    for f in extra:
        yield from f.read_text().splitlines()


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("table", type=Path)
    arg.add_argument("--source", type=Path)
    arg.add_argument("--extra", type=Path, nargs="*", default=[])
    arg.add_argument("--partial", action="store_true")
    a = arg.parse_args()
    if a.source:
        rows = list(gather(a.source, a.extra))
        audit(rows, a.partial)
        a.table.write_text("\n".join(rows) + "\n")
    else:
        audit(a.table.read_text().splitlines(), a.partial)


if __name__ == "__main__":
    main()
