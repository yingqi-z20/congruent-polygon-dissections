"""The build partitions and the independently replayable roots of each partition."""
import json
import re
from pathlib import Path

# The shared import closure of the 28 roots, plus everything below the joins.
CORE = "ArchAll BowSeal FineValid HexOffset PackedProof ProgressFan TipClose".split()
SECTORS = [
    [18], [19], [15], [3, 5, 6], [9, 7, 8], [2, 10], [11, 4],
    [12, 13], [16, 14], [17, 20], [21, 0, 1],
]
SPLIT = {15, 18, 19}


def partitions():
    # Each entry is (modules to build, lists of closed theorem roots to export).
    for sectors in SECTORS:
        modules = [f"Dual{i:02d}Join" for i in sectors]
        label = "dual-" + "-".join(map(str, sectors))
        if len(sectors) == 1 and sectors[0] in SPLIT:
            # Alternate the pieces, keeping both sides of every partition.
            source = Path(f"Hepta/{modules[0]}.lean").read_text()
            pieces = re.findall(r"\bpiece[0-9]+\b", source)
            if not pieces or len(set(pieces)) != len(pieces):
                raise ValueError(f"Unexpected piece list in {modules[0]}")
            roots = [f"Hepta.Offset.Dual.S{sectors[0]}.{p}" for p in pieces]
            yield label, modules, [roots[::2], roots[1::2]]
        else:
            yield label, modules, [[f"Hepta.Offset.Dual.S{i}.done" for i in sectors]]
    for order, count in [(3, 8), (6, 22)]:
        roots = [f"Hepta.Arc.full{order}_{i:02d}" for i in range(count)]
        yield f"arc-{order}", [f"All{order}"], [roots[::2], roots[1::2]]
    for order in (9, 12, 15, 18):
        yield f"fine-{order}", [f"AllFine{order}"], [[f"Hepta.Fine.all{order}"]]


BUILD = {"core": ["Challenge", *["Hepta." + m for m in CORE]]}
EXPORTS = {}
for group, modules, subsets in partitions():
    BUILD[group] = ["Hepta." + m for m in modules]
    EXPORTS[group] = {f"{group}-{i}": roots for i, roots in enumerate(subsets)}

LEAVES = {name: roots for group in EXPORTS.values() for name, roots in group.items()}
ROOTS = [n for roots in LEAVES.values() for n in roots]
if len(ROOTS) != len(set(ROOTS)) or sorted(sum(SECTORS, [])) != list(range(22)):
    raise ValueError("Duplicate root or incomplete sector partition")


if __name__ == "__main__":
    print("build=" + json.dumps(list(EXPORTS)))
    print("replay=" + json.dumps([{"group": "joins", "leaf": "joins"}] + [
        {"group": group, "leaf": name}
        for group, exports in EXPORTS.items() for name in exports
    ]))
