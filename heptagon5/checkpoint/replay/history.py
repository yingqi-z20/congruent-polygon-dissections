"""Compare the theorem's definition and all Hepta submodules with earlier project snapshots.
Run in the original tree containing the historical ZIPs. This does not build anything.
"""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[2]
OLD = ("lean-28-20261227", "lean-pause-20261228", "lean-nohub-20261228",
       "lean-dual-nine-20261228")
basic = "formal/Hepta/Basic.lean"
print("Basic.lean", hashlib.sha256((ROOT / basic).read_bytes()).hexdigest())
for tag in OLD:
    p = ROOT / "checkpoint" / (tag + ".zip")
    with zipfile.ZipFile(p) as z:
        names = sorted(n for n in z.namelist() if n.startswith("formal/Hepta/") and n.endswith(".lean"))
        if not names or basic not in names:
            raise RuntimeError(tag)
        different = [n for n in names if z.read(n) != (ROOT / n).read_bytes()]
        if different:
            raise RuntimeError(different)
        print(tag, hashlib.sha256(p.read_bytes()).hexdigest(), "matched", len(names), "Hepta submodules")
