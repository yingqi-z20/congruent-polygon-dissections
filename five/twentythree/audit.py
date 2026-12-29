"""Check the transition counts, digests and contact sets of the mixed archive.

This is an accounting check, not a verification of the geometric inequalities.
"""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import derive
from advance import EXTRA

ROOT = Path(__file__).resolve().parents[2] / "复核记录" / "二十三边形"


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def check_forms(raw):
    from replay import vertices

    sets = vertices(False)
    counts = {k: len(v) for k, v in sets.items()}
    seen = Counter()
    for line in raw.decode().splitlines():
        part, y = line.split(" Y ")
        j, d, k, ell, *xs = map(int, part.split())
        require(k == seen[j, d] and min(xs) + max(xs) == 2 * ell, line)
        sets[j, d].remove((tuple(xs), tuple(map(int, y.split()))))
        seen[j, d] += 1
    require(counts == seen and not any(sets.values()), "form count")
    print("groups", len(counts), "forms", sum(counts.values()))
    return counts


def summary(folder, level):
    (row,) = (
        line
        for line in (folder / "summary.txt").read_text().splitlines()
        if line.split()[:1] == [str(level)]
    )
    return row


def audit(fresh):
    from replay import PLAN, check_row

    names = ["mixed"] * 5 + [t[0] for t in EXTRA]
    PLAN[5:] = [t[1:] for t in EXTRA]
    form = (ROOT / "mixed/forms.txt").read_bytes()
    counts = check_forms(form)
    old = None
    opens = None
    compared = 0
    prev = None
    for lv, name in enumerate(names):
        folder = ROOT / name
        if not folder.is_dir() and lv >= 5:
            require(
                not any((ROOT / n).is_dir() for n in names[lv + 1 :]),
                "missing intermediate",
                lv,
            )
            break
        require(form == (folder / "forms.txt").read_bytes(), lv, "forms")
        if old and old != folder:
            require((folder / "input.txt").read_text().strip() == prev, lv, "input")
        line = summary(folder, lv)
        _, scale, tasks, *rest = line.split()
        require(str(PLAN[lv][0]) == scale, lv, "scale")
        raw = (folder / f"stage{lv}.txt").read_bytes()
        met = (folder / f"group{lv}.txt").read_bytes()
        require(sha256(raw).hexdigest() == rest[-1], lv, "digest")
        if fresh and (fresh / f"stage{lv}.txt").exists():
            require(
                (fresh / "forms.txt").read_bytes() == form
                and (fresh / f"stage{lv}.txt").read_bytes() == raw
                and (fresh / f"group{lv}.txt").read_bytes() == met
                and summary(fresh, lv) == line,
                lv,
                "fresh replay",
            )
            compared += 1
        if not lv:
            work = {(j, d, -1): 0 for j, d in counts}
        elif lv == 2:
            work = {
                (j, d, k): m
                for (j, d, _), m in opens.items()
                for k in range(counts[j, d])
            }
        else:
            work = dict(opens)
        batch = PLAN[lv][-1]
        require(
            sum(max(1, (x + batch - 1) // batch) for x in work.values()) == int(tasks),
            lv,
            "tasks",
        )
        opens, nb = Counter(), Counter()
        tw = 0
        for rec in raw.decode().splitlines():
            j, d, k, row = rec.split(" ", 3)
            key = int(j), int(d), int(k)
            require(key in work, lv, key)
            opens[key] += 1
            nb[key] += check_row(row)
            t = list(map(int, row.split(" T ")[1].split()))
            tw += sum(b - a for a, b in zip(t[::2], t[1::2]))
        stat = [0] * 8
        for rec in met.decode().splitlines()[1:]:
            j, d, k, *det = map(int, rec.split())
            key = j, d, k
            require(
                len(det) == 8
                and min(det) >= 0
                and work.pop(key) == det[0]
                and det[-2:] == [opens[key], nb[key]],
                lv,
                key,
            )
            stat = [a + b for a, b in zip(stat, det)]
        require(not work and stat == list(map(int, rest[:-1])), lv, "accounting")
        if lv == 6:
            zero = lambda x: [s for s in x.splitlines() if s.startswith(b"0 ")]
            require(zero(raw) == zero((old / "stage5.txt").read_bytes()), "J=0 changed")
        print(
            lv,
            name,
            "input",
            stat[0],
            "rows",
            stat[-2],
            "bands",
            stat[-1],
            "width numerator",
            tw,
        )
        old, prev = folder, line
    if fresh:
        require(compared > 0, "no replay to compare")
        print("matched stages", compared)
    print("remaining bands", sum(nb.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as name:
        tmp = Path(name)
        derive.build(tmp)
        sys.path.insert(0, str(tmp / "p23"))
        audit(args.fresh)
