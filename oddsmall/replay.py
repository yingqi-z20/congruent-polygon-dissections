"""正七边形五等分共同归约及反射分支的单进程复核。用 --help 查看选项。"""

import argparse
import ast
import itertools
import math
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


HERE = Path(__file__).resolve().parent
# 依次为可选的 C++ 程序、执行该程序的 Python 脚本、另存的中间表。
TASKS = {
    "orbit":    ("orbit", None, None),
    "cluster":  ("cluster", None, None),  # m=21 的独立验证
    "m28":      (None, "verify_m28.py", "m28_ranks.txt"),
    "six":      ("six", None, None),
    "m42":      ("lines", "verify_m42.py", "m42_lines.txt"),
    "nine":     ("nine", None, None),
    "more":     ("angles", "verify_more.py", "more_angles.txt"),
    "constants":  (None, "verify_constants.py", None),
    "identities": (None, "check_identities.py", None),
    "span":     (None, "verify_span.py", None),
    "ap":       ("ap", None, None),
    "gap":      (None, "verify_gap.py", None),
    "smallmix": (None, "verify_smallmix.py", None),
    "chord":    ("chord", None, None),
    "negative": (None, "verify_negative.py", None),
    "half":     ("half", None, None),
    "positive": (None, "verify_positive.py", None),
    "sectors":  (None, "verify_sectors.py", None),
    "offset":   ("offset", None, None),
}


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def expected(name):
    if name == "cluster":
        return [f"n=7 a={a}" for a in (1, 2, 3)]
    if name == "offset":
        return [f"beta={b} angle={a}/64" for b in (0, 1) for a in range(64)]
    if name == "ap":
        prefix = [f"h={h} beta={b} step={t} " for h in (12, 15, 18)
                  for t in range(1, (h+1)//2) if math.gcd(h, t) == 1
                  for b in range(1 + int(h % 2 == 0))]
    elif name == "nine":
        prefix = [f"step={t} " for t in (1, 2, 4)]
    else:
        prefix = [""]
    n = 8 if name == "orbit" else 16
    return [f"{p}n=7 v=[{i},{i+1}]/{n}" for p in prefix for i in range(n)]


def validate_boxes(name, lines):
    pattern = (r"(.+?)  boxes=(\d+)  unresolved=0  (?:proofs=(\d+)  )?"
               r"excluded=((?: \d+)+)(?:  dual=(\d+))?")
    keys = expected(name)
    require(len(lines) == len(keys), (name, len(lines), len(keys)))
    total = 0
    for key, text in zip(keys, lines):
        m = re.fullmatch(pattern, text)
        require(m and m[1] == key, (key, text))
        count = int(m[2])
        require(count > 0 and count == sum(map(int, m[4].split())) + int(m[5] or 0),
                (name, text))
        total += count
    return f"{len(keys)} cases, {total} leaves, unresolved=0"


def validate(name, text, intermediate):
    """检查分组、计算日志是否完整。这里不代替由数学验证器逐项重算。"""
    lines = text.splitlines()
    require(lines, f"{name} 没有输出")
    if name in ("orbit", "cluster", "six", "nine", "ap", "offset"):
        return validate_boxes(name, lines)
    if name in ("chord", "half"):
        keys = (["m=1 both=0", "m=2 both=0", "m=2 both=1"] if name == "chord"
                else ["sign=1", "sign=-1"])
        for key, line in zip(keys, lines, strict=True):
            m = re.fullmatch(r"(.+) nodes=(\d+) leaves=(\d+) maxdepth=(\d+)", line)
            require(m and m[1] == key and int(m[2]) == 2*int(m[3])-1, (key, line))
    elif name == "m28":
        source = [1, 3, 9, 11, 13, 15, 17, 23, 25, 27]
        require(lines == ["p=1000000009 root=171158390  groups=210  rank=792 in every group"], text)
        data = [tuple(map(int, row.split())) for row in intermediate.splitlines()]
        require(data == [g+(792,) for g in itertools.combinations(source, 6)], name)
    elif name == "m42":
        summary = lines[-1]
        require(summary.startswith("checked 84 "), summary)
        stats = ast.literal_eval(summary[len("checked 84 "):])
        require({k: v for k, v in stats.items() if k != "lines"} ==
                dict(direct=15, systems=858, modes16=6, modes14=30, modes12=18, mixed=15),
                summary)
        cases = [l for l in lines if l.startswith("angles ")]
        require(len(lines) == 139 and len(cases) == 54, name)
        require(sum(int(l.split("lines=")[1].split()[0]) for l in cases) == stats["lines"],
                name)
        data = iter(intermediate.splitlines())
        require(next(data) == "54", name)
        count = 0
        for _ in range(54):
            a, b, c, beta, n = map(int, next(data).split())
            require(beta in (0, 1) and 0 <= min(a, b, c) <= max(a, b, c) < 42 and n > 0, name)
            for _ in range(n):
                v = list(map(int, next(data).split()))
                require(len(v) == 12 and all(x <= y for x, y in zip(v[::2], v[1::2])), name)
            count += n
        require(not list(data) and count == stats["lines"], name)
        return summary
    elif name == "more":
        require(lines[0] == "m=84..2940, step=42, orbits=3767" and len(lines) == 2, name)
        require(ast.literal_eval(lines[1]) == dict(D=137, M1=1, M2=107, MA=29, angles84=12,
                                                  filtered=3455, h21=2, h9=36), name)
        order = 84
        count = 0
        for row in intermediate.splitlines():
            if row == f"{order} done":
                order += 42
            else:
                m, a, b, c, beta = map(int, row.split())
                require(order == m and 0 <= min(a, b, c) <= max(a, b, c) < m
                        and beta in (0, 1), row)
                count += 1
        require(order == 2940+42 and count == 3767, name)
    elif name in ("identities", "constants"):
        require(lines == [f"{name} verified"], name)
    elif name == "span":
        require([int(l.split()[0]) for l in lines] == [*range(12, 43, 3), 48], name)
    elif name == "smallmix":
        require(all("triples 0" in l for l in lines if "sectors" in l), name)
    elif name == "sectors":
        require(len(lines) == 5, name)
    elif name in ("negative", "positive"):
        require(len(lines) == 9, name)
    elif name == "gap":
        require("order 2" in text and "order 3" in text, name)
    else:
        raise RuntimeError(name)
    return f"{len(lines)} rows"


def replay(name, temp, args):
    cpp, py, table = TASKS[name]
    if args.check_logs:
        text = (args.check_logs/f"{name}.log").read_text(encoding="utf8")
        table_text = (args.check_logs/table).read_text(encoding="ascii") if table else ""
    else:
        cmd = [sys.executable, "-B", "-u", py] if py else []
        if cpp:
            flags = (["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
                     if args.ubsan else ["-O3"])
            binary = temp/f"verify_{cpp}"
            subprocess.run([args.cxx, "-std=c++17", "-Wall", "-Wextra", *flags,
                            f"verify_{cpp}.cpp", "-o", binary], check=True, cwd=HERE)
            cmd.append(binary)
        if table:
            cmd.append(temp/table)
        text = subprocess.check_output(cmd, text=True, cwd=HERE)
        table_text = (temp/table).read_text(encoding="ascii") if table else ""
    result = validate(name, text, table_text)
    if args.save:
        args.save.mkdir(parents=True, exist_ok=True)
        (args.save/f"{name}.log").write_text(text, encoding="utf8")
        if table:
            (args.save/table).write_text(table_text, encoding="ascii")
    print(f"  OK  {result}", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("请启用 Python 断言")
    ap = argparse.ArgumentParser(description=__doc__)
    select = ap.add_mutually_exclusive_group()
    select.add_argument("--only", nargs="+", choices=tuple(TASKS), help="只执行列明的项目")
    select.add_argument("--quick", action="store_true", help="跳过耗时最长的 offset")
    action = ap.add_mutually_exclusive_group()
    action.add_argument("--save", type=Path, help="把成功的输出与中间表写入指定目录")
    action.add_argument("--check-logs", type=Path, help="仅核对已有日志格式与计数，不重算")
    ap.add_argument("--ubsan", action="store_true", help="给 C++ 程序启用未定义行为检查")
    ap.add_argument("--cxx", default=os.environ.get("CXX", "c++"), help="C++17 编译器路径")
    args = ap.parse_args()
    for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
                "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        os.environ[key] = "1"
    os.environ["PYTHONHASHSEED"] = "0"
    if args.check_logs:
        print("仅核对日志格式与计数，不重新执行数学验证。")
    with tempfile.TemporaryDirectory() as tmp:
        for name in (args.only or TASKS):
            if args.quick and name == "offset":
                continue
            print(name, flush=True)
            replay(name, Path(tmp), args)
    print("所选项目已通过。" if not args.check_logs else "所选日志的格式与计数符合预期。")


if __name__ == "__main__":
    main()
