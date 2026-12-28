"""Optional checks on the source layout. The Lean checker handles mathematical validity.
The regular expressions here describe just this project's module headers and syntax.
"""
from pathlib import Path
import collections
import hashlib
import json
import os
import re
import sys
from replay import collect

CHECK = Path(__file__).resolve().parent
FORMAL = CHECK.parent / "formal"


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def audit():
    os.chdir(FORMAL)
    seen = set()
    mods = []
    collect("Hepta", mods, seen)
    files = sorted(Path("Hepta").glob("*.lean"))
    require(set(mods) == {"Hepta." + x.stem for x in files}, "Import graph mismatch")
    print("Hepta/ sources reachable by import",len(files))
    bad = re.compile(rb"\b(?:sorry|sorryAx|admit|native_decide|ofReduceBool|ofReduceNat|unsafe|implemented_by|extern|skipKernelTC)\b"
                     rb"|^\s*(?:(?:private|public|protected)\s+)?axiom\b",re.MULTILINE)
    byKernel = 0
    total = 0
    generated = {}
    sources = [Path("Hepta.lean"), *files, Path("Audit.lean"), Path("GoalCheck.lean")]
    for path in sources:
        data = path.read_bytes()
        total += len(data)
        match = bad.search(data)
        if match:
            raise SystemExit(f"Check {path}:{data[:match.start()].count(bytes([10]))+1} {match.group()!r}")
        byKernel += data.count(b"decide +kernel")
        if re.fullmatch("Dual[0-9]{2}(?:Join|Clauses[0-9]+|Part[0-9]+)",path.stem):
            generated[path.as_posix()] = hashlib.sha256(data).hexdigest()
    print("Scan passed",len(sources),"Lean sources",total,"bytes")
    print("Occurrences of 'decide +kernel'",byKernel)
    print("Sector modules",len(generated))
    counters = collections.Counter()
    for i in range(22):
        name = f"list{i:02d}.json"
        data = (CHECK / "dual" / name).read_bytes()
        m = json.loads(data)
        generated["Hepta/" + name] = hashlib.sha256(data).hexdigest()
        require(m["s"] == i, "Wrong sector " + name)
        expected = set()
        for n, imports, duration, size in m["data"]:
            expected.add("Hepta/" + n + ".lean")
        found = {k for k in generated if k.startswith(f"Hepta/Dual{i:02d}")}
        require(found == expected, "Module list mismatch " + name)
        counters["leaves"] += m["ends"]
        counters["modules"] += len(expected)
    want = {}
    for line in (CHECK / "dual-sources.sha256").read_text().splitlines():
        h,k = line.split("  ",1)
        require(k not in want,"Duplicate path " + k)
        want[k] = h
    require(want == generated, "Generated sources and regeneration manifest do not match")
    print("Sector manifests and generated sources matched",len(generated))
    print("Leaf total in sector manifests",counters["leaves"])
    print("This scan is a source cross-check, not a kernel replay.")


if __name__ == "__main__":
    audit()
