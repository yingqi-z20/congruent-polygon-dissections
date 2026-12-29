"""Replay two-column exclusions. Requires Python 3.10+ and C++17 with __int128."""
from itertools import product
import lzma
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
from cases import cases


def canonical(word):
    x, s = word[:5], word[5:]
    if x.count("1") < 3:
        x = x.translate(str.maketrans("01", "10"))

    def canon(x, s):
        if s[0] == "-":
            s = s.translate(str.maketrans("+-", "-+"))
        return x+s
    return min(canon(x, s), canon(x[::-1], s[::-1]))


def check_cases():
    raw = ("".join(t) for t in product(*(["01"]*5 + ["+-"]*5)))
    universe = {canonical(w) for w in raw if len(set(w[:5]))*len(set(w[5:])) == 4}
    assert set(cases) == universe and len(cases) == len(universe) == 117
    return universe


def check(cmd, key):
    path = Path("proofs", key + ".cert.xz")
    with lzma.open(path, "rb") as source, tempfile.TemporaryFile() as data:
        shutil.copyfileobj(source, data)
        data.seek(0)
        result = subprocess.run([cmd], stdin=data, stdout=subprocess.PIPE,
                                check=True, text=True)
    line, = result.stdout.splitlines()
    word, *fields = line.split()
    assert word == key and len(fields) % 2 == 0
    values = dict(zip(fields[::2], map(int, fields[1::2])))
    assert values["pending"] == 0
    print(line, flush=True)
    return values


def main(keys):
    if not __debug__:
        sys.exit("Do not disable assertions")
    os.chdir(Path(__file__).resolve().parent)
    all_keys = check_cases()
    proved = {p.name.removesuffix(".cert.xz") for p in Path("proofs").glob("*.cert.xz")}
    assert proved and proved <= all_keys
    print("normalized", len(all_keys), "certificates", len(proved), "remaining", len(all_keys-proved))
    print("unproved", *sorted(all_keys-proved), flush=True)
    if not keys:
        keys = sorted(proved)
    assert len(set(keys)) == len(keys) and set(keys) <= proved
    for k, script in [("00111+-+++", "bars.py"), ("00111++-++", "strip.py"), ("01111++-++", "ladder.py")]:
        if k in keys:
            subprocess.run([sys.executable, "-B", script], check=True)
    if any(k in keys for k in ("00111++++-", "00111+++-+")):
        subprocess.run([sys.executable, "-B", "bands.py"], check=True)
    if "01111+++-+" in keys:
        for script in ("ladder.py", "upper.py"):
            subprocess.run([sys.executable, "-B", script], check=True)
    if any(k in keys for k in ("11011+-+-+", "11011+---+")):
        subprocess.run([sys.executable, "-B", "ratio2.py"], check=True)
    with tempfile.TemporaryDirectory() as d:
        cmd = str(Path(d, "reader"))
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        "check.cpp", "-o", cmd], check=True)
        stats = [check(cmd, key) for key in keys]
    print("verified", len(stats), flush=True)
    fields = list(stats[0])
    for name in fields:
        agg = max if name in {"largest_core", "depth", "rays", "coordinate"} else sum
        print(agg.__name__, name, agg(r[name] for r in stats))


if __name__ == "__main__":
    main(sys.argv[1:])
