"""Validate sequential accounting, contact options and file completeness, not geometry."""

import argparse
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import derive
from groups import vertices

ARCHIVE = Path(__file__).resolve().parents[2] / "复核记录" / "二十九边形" / "mixed"


def require(ok, *details):
    if not ok:
        raise ValueError(*details)


def check_forms(raw):
    table = vertices()
    counts = {k: len(v) for k, v in table.items()}
    indices = Counter()
    for row in raw.splitlines():
        xy, opts = row.split(" C")
        x, y = xy.split(" Y ")
        j, d, idx, ell, *xs = map(int, x.split())
        require(idx == indices[j, d] and xs[0] + xs[-1] == 2 * ell, row)
        indices[j, d] += 1
        table[j, d].remove(
            (tuple(xs), tuple(map(int, y.split())), tuple(map(int, opts.split())))
        )
    require(counts == indices and not any(table.values()), "incomplete families")
    print("groups", len(counts), "families", sum(counts.values()))
    return counts


def audit(folders, fresh, plan, check_row):
    forms = (folders[0] / "forms.txt").read_text()
    counts = check_forms(forms)
    pending = Counter()
    previous = None
    level = compared = 0
    for folder in folders:
        require((folder / "forms.txt").read_text() == forms, folder)
        if level:
            require(
                (folder / "input.txt").read_text().strip() == previous,
                "transition",
                level,
            )
        runs = [
            r
            for r in (folder / "summary.txt").read_text().splitlines()
            if r and r[0].isdigit()
        ]
        require(runs, "missing summary")
        for line in runs:
            i, scale, tasks, *rest, digest = line.split()
            require(int(i) == level and scale == str(plan[level][0]), "stage", level)
            batch = plan[level][-1]
            if level == 0:
                work = {(j, d, -1): 0 for j, d in counts}
            elif level == 2:
                work = {
                    (j, d, k): v
                    for (j, d, _), v in pending.items()
                    for k in range(counts[j, d])
                }
            else:
                work = dict(pending)
            require(
                work
                and sum(max(1, (v + batch - 1) // batch) for v in work.values())
                == int(tasks),
                "tasks",
                level,
            )
            raw = folder / f"stage{level}.txt"
            log = folder / f"group{level}.txt"
            if fresh and (fresh / raw.name).exists():
                for f in (raw, log, folder / "forms.txt"):
                    require(f.read_bytes() == (fresh / f.name).read_bytes(), "fresh", f)
                require(
                    line in (fresh / "summary.txt").read_text().splitlines(),
                    "fresh summary",
                )
                compared += 1
            pending, bands = Counter(), Counter()
            check = sha256()
            with raw.open("rb") as src:
                for record in src:
                    check.update(record)
                    j, d, k, row = record.decode("ascii").split(" ", 3)
                    key = int(j), int(d), int(k)
                    require(key in work, level, key)
                    pending[key] += 1
                    bands[key] += check_row(row)
            require(check.hexdigest() == digest, "digest", level)
            total = [0] * 8
            for row in log.read_text().splitlines()[1:]:
                j, d, k, *values = map(int, row.split())
                key = j, d, k
                require(
                    len(values) == 8
                    and min(values) >= 0
                    and work.pop(key) == values[0]
                    and values[-2:] == [pending[key], bands[key]],
                    level,
                    key,
                )
                total = [x + y for x, y in zip(total, values)]
            require(not work and total == list(map(int, rest)), "summary", level)
            print(
                "level",
                level,
                "tasks",
                tasks,
                "input",
                total[0],
                "rows",
                total[-2],
                "bands",
                total[-1],
                "digest OK",
            )
            level += 1
            previous = line
    if fresh:
        require(compared, "no fresh stages compared")
        print("matched stages", compared)
    print("remaining rows", sum(pending.values()), "bands", sum(bands.values()))
    return bool(pending)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runs", type=Path, nargs="*")
    parser.add_argument("--fresh", type=Path)
    parser.add_argument("--complete", action="store_true")
    parser.add_argument(
        "--advance",
        action="store_true",
        help="use the separate endpoint pass from level 2",
    )
    args = parser.parse_args()
    with TemporaryDirectory(prefix="check-p29-") as folder:
        base = Path(folder)
        derive.build(base)
        sys.path.insert(0, str(base / "p29"))
        import replay

        if args.advance:
            import advance

            replay.PLAN[2:] = [t[1:] for t in advance.EXTRA]
        pending = audit(
            args.runs or [ARCHIVE], args.fresh, replay.PLAN, replay.check_row
        )
    if args.complete and pending:
        raise ValueError("unresolved regions remain")
