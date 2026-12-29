"""复算未完成的两列树。任何含问号的排列都仍未定。"""
from pathlib import Path
from tempfile import TemporaryDirectory
import lzma
import os
import subprocess
import sys

from verify import check_cases


def paths(data, path):
    line = next(data).strip()
    if line.startswith("S "):
        cut = line[2:]
        yield from paths(data, path + ["0 " + cut])
        yield from paths(data, path + ["1 " + cut])
    elif line.startswith(("J ", "Z ")):
        for _ in range(int(line.split()[1])):
            coeffs = list(map(int, next(data).split()))
            assert len(coeffs) == 14
            extra = []
            for v in (coeffs[:7], coeffs[7:]):
                if any(v):
                    for sign in (1, -1):
                        extra.append("0 " + " ".join(str(sign*x) for x in v))
            yield from paths(data, path + extra)
    elif line.startswith("? "):
        yield int(line[2:]), path


def extract(key):
    with lzma.open(Path("partial", key + ".cert.xz"), "rt", encoding="ascii") as f:
        assert next(f).split() == ["CASE", key]
        n = 0
        for index, constraints in paths(f, []):
            n += 1
            assert index == n
            print(n, len(constraints), *constraints)
        t, _, remaining = next(f).split()
        assert t == "END" and int(remaining) == n > 0 and not f.read().strip()


def run(keys):
    universe = check_cases()
    done, todo = ({p.name.removesuffix(".cert.xz") for p in Path(d).glob("*.cert.xz")}
                  for d in ("proofs", "partial"))
    assert not done & todo and done | todo <= universe
    if not keys:
        assert done | todo == universe
        keys = sorted(todo)
    assert len(keys) == len(set(keys)) and set(keys) <= todo
    with TemporaryDirectory() as folder:
        cmd = str(Path(folder, "reader"))
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        "check.cpp", "-o", cmd], check=True)
        for k in keys:
            with lzma.open(Path("partial", k + ".cert.xz")) as data, subprocess.Popen(
                    [cmd, "--partial"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
                with p.stdin as stream:
                    while block := data.read(1 << 20):
                        stream.write(block)
                line = p.stdout.read().decode("ascii").strip()
                assert p.wait() == 0
            word, *fields = line.split()
            assert word == k and len(fields) % 2 == 0
            assert dict(zip(fields[::2], map(int, fields[1::2])))["pending"] > 0
            print(line, flush=True)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("请启用断言")
    os.chdir(Path(__file__).resolve().parent)
    if len(sys.argv) == 3 and sys.argv[1] == "--paths":
        assert sys.argv[2] in check_cases()
        extract(sys.argv[2])
    else:
        run(sys.argv[1:])

