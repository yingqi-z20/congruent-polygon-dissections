"""Pack exploratory outcomes and recount them without running any solver.

--pack PATH reads completed JSONL batches named in 搜索记录.md.
The default reads the compact records alongside this script. The order of
the three tilt series is the initial config-generator order, pre-shuffle.
"""

import argparse
import gzip
import json
from collections import Counter, defaultdict
from math import gcd, lcm
from pathlib import Path

TILT = {
    "tilt1": (58656, 3, [9, 18, 27, 36, 45, 54, 63, 72, 81, 90]),
    "tiltdeep": (5984, 6, [9, 18, 27, 36]),
    "tiltint": (26780, 4, [27, 36]),
}
ORDER = [0, 9, 18, 19, 20, 21]
CODE = {False: "F", None: "?", True: "T"}


def lines(folder, name):
    with (folder / (name + ".jsonl")).open() as f:
        yield from map(json.loads, f)


def configs(name):
    if name == "tiltint":
        import tilt_integral

        yield from tilt_integral.configs()
    else:
        import tilt

        for p in dict.fromkeys(tilt.configs(TILT[name][2])):
            yield p, None


def verdict(chars, count):
    if "F" in chars:
        return "F"
    if "?" in chars or len(chars) != count:
        return "?"
    return "T"


def pack_tilt(folder, name):
    size, count, orders = TILT[name]
    available = {}
    for row in lines(folder, name):
        label = None
        if name == "tiltint":
            label, row = row
        spec = tuple(row[0][0])
        assert spec not in available and all(tuple(a[0]) == spec for a in row)
        assert [a[1] for a in row] == ORDER[: len(row)]
        values = "".join(CODE[a[5]] for a in row)
        assert "F" not in values[:-1] and (values.endswith("F") or len(row) == count)
        available[spec] = (label, values)
    assert len(available) == size
    by_order = defaultdict(list)
    for spec, label in configs(name):
        tag, values = available.pop(spec)
        assert tag == (list(label) if label else None)
        M, k, b, d, n, o, rot = spec
        m = lcm(3, M // gcd(k, M))
        assert m in orders and (b, o) == (3, 0)
        by_order[m].append(values)
    assert not available
    return {str(k): ",".join(v) for k, v in sorted(by_order.items())}


def pack36(folder):
    seen = defaultdict(dict)
    for name, trials in [("orbit36", range(4)), ("orbit36b", range(4, 10))]:
        for row in lines(folder, name):
            seq, j = row[:2]
            assert j in trials and j not in seen[seq]
            seen[seq][j] = CODE[row[5]]
    assert sorted(seen) == list(range(720))
    result = []
    for i in range(720):
        assert sorted(seen[i]) == list(range(len(seen[i])))
        values = "".join(seen[i][k] for k in range(len(seen[i])))
        assert len(values) == (4 if "F" in values[:4] else 10)
        result.append(values)
    return ",".join(result)


def pack_seams(folder, name, depths):
    all_rows = {}
    for d in depths:
        for row in lines(folder, name + str(d)):
            key = tuple(row[:-5])
            assert row[-5] == int(str(d)[0])
            status = row[-3]
            result = "F" if "unsat" in status else "?" if "unknown" in status else "T"
            assert result != "T" or set(status) == {"sat"}
            rec = all_rows.setdefault(key, {})
            assert d not in rec
            rec[d] = result
    groups = defaultdict(list)
    for key, r in sorted(all_rows.items()):
        assert 0 in r and 2 in r
        if name == "rational":
            assert (3 in r) == (r[0] != "F")
            assert ("3b" in r) == (r.get(3) == "?")
        groups[key[0]].append("".join(r.get(i, "-") for i in depths))
    assert len(all_rows) == (5454 if name == "jump" else 6200)
    return {str(k): ",".join(v) for k, v in sorted(groups.items())}


def pack_h9(folder):
    candidates, result = None, []
    for name, size, count in [("ph9a", 407160, 4), ("ph9b", 20, 20), ("ph9c", 2, 36)]:
        totals = Counter()
        survivors = []
        for row in lines(folder, name):
            spec = tuple(row[0][0])
            if candidates is not None:
                candidates.remove(spec)
            assert all(spec == tuple(a[0]) for a in row)
            v = verdict("".join(CODE[a[5]] for a in row), count)
            totals[v] += 1
            if v != "F":
                survivors.append(spec)
        assert not candidates and sum(totals.values()) == size
        candidates = set(survivors)
        assert len(candidates) == len(survivors)
        result.append([name, dict(totals), sorted(survivors)])
    return result


def pack(folder):
    data = {
        "orbit36": pack36(folder),
        "jump": pack_seams(folder, "jump", (0, 2)),
        "rational": pack_seams(folder, "rational", (0, 2, 3, "3b")),
        "h9": pack_h9(folder),
    }
    for name in TILT:
        data[name] = pack_tilt(folder, name)
    return data


def report(data):
    print("series order cases false unknown all_true")
    for name, (size, count, orders) in TILT.items():
        total = Counter()
        for m in orders:
            rows = data[name].get(str(m), "").split(",")
            assert all(0 < len(x) <= count and set(x) <= set("TF?") for x in rows)
            assert all(
                "F" not in x[:-1] and (x.endswith("F") or len(x) == count) for x in rows
            )
            c = Counter(verdict(x, count) for x in rows)
            total += c
            print(name, m, len(rows), c["F"], c["?"], c["T"])
        assert sum(total.values()) == size
        print(name, "total", size, total["F"], total["?"], total["T"])
    # Both generators visit a common order in precisely the same sequence.
    paired = Counter()
    for m in TILT["tiltdeep"][2]:
        shallows = data["tilt1"][str(m)].split(",")
        deeper = data["tiltdeep"][str(m)].split(",")
        assert len(shallows) == len(deeper)
        paired.update(verdict(x, 3) + verdict(y, 6) for x, y in zip(shallows, deeper))
    print("shallow/deep", sum(paired.values()), dict(sorted(paired.items())))
    c = Counter(verdict(x, 10) for x in data["orbit36"].split(","))
    assert sum(c.values()) == 720
    print("orbit36", 36, 720, c["F"], c["?"], c["T"])
    for name, c, left in data["h9"]:
        assert len(left) == c.get("?", 0) + c.get("T", 0)
        print(
            name, "total", sum(c.values()), c.get("F", 0), c.get("?", 0), c.get("T", 0)
        )
    for name in ["jump", "rational"]:
        for angle, items in data[name].items():
            c = Counter(items.split(","))
            print(name, angle, sum(c.values()), dict(sorted(c.items())))


def examples(data):
    for name in TILT:
        rows = {int(k): iter(v.split(",")) for k, v in data[name].items()}
        shown = Counter()
        for spec, tag in configs(name):
            m = lcm(3, spec[0] // gcd(spec[0], spec[1]))
            values = next(rows[m])
            if verdict(values, TILT[name][1]) == "T" and shown[m] < 2:
                print(name, m, spec, tag, values)
                shown[m] += 1
        assert all(not list(a) for a in rows.values())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pack", type=Path)
    parser.add_argument("--examples", action="store_true")
    parser.add_argument(
        "--path", type=Path, default=Path(__file__).with_name("search_status.json.gz")
    )
    args = parser.parse_args()
    if args.pack:
        data = pack(args.pack)
        report(data)
        args.path.write_bytes(
            gzip.compress(json.dumps(data, separators=(",", ":")).encode(), mtime=0)
        )
    else:
        data = json.loads(gzip.decompress(args.path.read_bytes()))
        report(data)
    if args.examples:
        examples(data)
