"""分别复核每个实例的有限证书，检查与起始表的关系。

Python 3.10 以上标准库。例：
    python3 -B 复核.py
    python3 -B 复核.py 9,30 12,14
    python3 -B 复核.py --list
流和路径证书只能验证存在性证明中的有限检查，不能代替文稿中的一般引理。
"""
from pathlib import Path
import argparse
import csv
import subprocess
import sys
import time


root = Path(__file__).resolve().parent


def read(path):
    with path.open(encoding="utf-8",newline="") as f:
        return list(csv.DictReader(f))


def index():
    base = root/"baseline"
    rows = read(base/"initial.csv")
    initial = {(int(x["n"]), int(x["k"])):x["status"] for x in rows}
    assert len(initial)==len(rows)==840
    tests = {}
    for obj in read(base/"proofs.csv"):
        n,k = int(obj["n"]),int(obj["k"])
        assert (n,k) not in tests
        path = root / obj["directory"]
        assert (path / obj["proof"]).is_file(), path
        for file in obj["checks"].split():
            assert (path / file).is_file(), path/file
        assert obj["kind"] in ("coordinates","existence")
        assert obj["motions"] in ("all","direct")
        if (n,k) in initial:
            assert initial[n,k]=="unknown", (n,k,initial[n,k])
        tests[n,k] = obj
    return initial,tests


def main():
    if not __debug__:
        raise RuntimeError("请启用断言，去掉 -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs",nargs="*",help="实例 n,k")
    parser.add_argument("--list",action="store_true",help="只核对文件是否齐全及题表状态")
    args = parser.parse_args()
    initial,tests = index()
    selected = [tuple(map(int,s.split(","))) for s in args.pairs] or tests.keys()
    if not args.list:
        needs_mesh = {(10,16), (10,18), (10,28), (15,16), (30,26)}
        missing = [key for key in selected if key in needs_mesh and
                   not (root/tests[key]["directory"]/"mesh.txt.xz").is_file()]
        if missing:
            parser.error(f"缺少权重网格 {missing}。按 复核记录/续研/README.md 下载资料包后执行 "
                         "python3 -B audit/supplements.py --install five-positive.zip")
    start = time.monotonic()
    done = extras = 0
    for key in selected:
        if key not in tests:
            parser.error(f"未列入复核目录的实例 {key}")
        obj = tests[key]
        path = root/obj["directory"]
        kind = "原型坐标" if obj["kind"]=="coordinates" else "有限证书"
        in_table = key in initial
        print(key,kind,"基线未定" if in_table else "超出基线",obj["directory"],flush=True)
        if not args.list:
            for name in obj["checks"].split():
                subprocess.run([sys.executable,"-B",name],cwd=path,check=True)
        if in_table:
            done += 1
        else:
            extras += 1
    label = "仅检查目录" if args.list else "有限检查通过"
    print(f"{label}，表内 {done} 项，表外 {extras} 项。用时 {time.monotonic()-start:.1f} 秒。")


if __name__=="__main__":
    main()
