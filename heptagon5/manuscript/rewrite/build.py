"""排版《正七边形不能全等五分 · 证明导读（重写版）》。

用法（任意目录下，Python 3.10+，需要 XeLaTeX）::

    python3 -B build.py
    python3 -B build.py --work /空目录    # 保留中间文件

脚本先从档案里读出数字并互相核对，生成 data.tex，再运行 XeLaTeX。
任何一项核对不符都会报错，不产生 PDF。脚本不运行 Lean，也不修改项目里的其他文件。
"""
from pathlib import Path
import argparse
import csv
import os
import re
import shutil
import subprocess
import tempfile
from hashlib import sha256

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]                      # heptagon5/
REPLAY = ROOT / "checkpoint/replay"
TITLE = "正七边形全等五分不可行的形式化证明（重写版）"
SOURCES = ["book.tex", "front.tex", "part1.tex", "part2.tex", "part3.tex",
           "part4.tex", "part5.tex", "part6.tex", "back.tex"]
# \mono{...} 里首字母大写、但不是 formal/Hepta 下模块名的词
NOT_MODULES = {"Init", "On", "Off", "Five", "Dissects", "Polygonal", "GoalCheck", "Regions"}
TOTALS = {"B": 1024539, "F": 614973, "C": 217609, "R": 1421925, "leaves": 1639534,
          "rays": 3873207, "terms": 19622069, "blocks": 57687, "reuse": 721919}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rows(path):
    with path.open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def num(n):
    """整数加千位间隔，供数学模式使用。"""
    return format(n, ",").replace(",", r"\,")


def table():
    """22 个角带的结点数：从证明体读出的记录，逐列对照生成前的统计。"""
    src = rows(REPLAY / "leaf-apple.log")
    ref = rows(ROOT / "checkpoint/dual/counts.csv")
    require(len(src) == 22 and len(ref) == 23 and ref[-1]["sector"] == "all", "sector count")
    leaves = [int(a["leaves"]) for a in src]
    lines = []
    for j, row in enumerate(src):
        require(int(row["sector"]) == j and all(row[k] == v for k, v in ref[j].items()),
                f"disagreement in sector {j}")
        b, f, r, c, total = [int(row[k]) for k in ("B", "F", "R", "C", "leaves")]
        require(total == r + c == b + f + 1, f"tree identity {j}")
        bars = "".join(r"{\color{%s}\rule{%0.2fpt}{5.6pt}}" % (col, 96 * n / max(leaves))
                       for col, n in (("teal", r), ("edge", c)))
        lines.append(" & ".join([str(j)] + ["$%s$" % num(n) for n in (b, f, r, c, total)])
                     + " & " + bars + r"\\")
    for k, expected in TOTALS.items():
        require(sum(int(a[k]) for a in src) == expected, k)
        if k in ref[-1]:
            require(int(ref[-1][k]) == expected, k)
    require(TOTALS["R"] + TOTALS["C"] == TOTALS["B"] + TOTALS["F"] + 22 == TOTALS["leaves"], "totals")
    lines.append(r"\midrule")
    lines.append(r"\key{合计} & " + " & ".join(r"$\symbf{%s}$" % num(TOTALS[k])
                 for k in ("B", "F", "R", "C", "leaves")) + r" & \\")
    most, least = leaves.index(max(leaves)), leaves.index(min(leaves))
    note = (r"第 $%d$ 号角带的叶子最多（$%s$ 片），第 $%d$ 号最少（$%s$ 片）。"
            % (most, num(max(leaves)), least, num(min(leaves))))
    return (r"\newcommand{\numrows}{%" + "\n" + "\n".join(lines) + "%\n}\n"
            + r"\newcommand{\sectornote}{" + note + "}\n")


def example():
    """第 16 章的叶子：从 ActualLeaf.lean 读出证书整数并解码。"""
    txt = (REPLAY / "ActualLeaf.lean").read_text(encoding="utf-8")
    n = int(re.search(r"def code\s*:.*?:=\s*(\d+)", txt, re.S)[1])
    m = n >> 4
    weights = []
    for _ in range(n % 16):
        weights.append((m % 256, (m >> 8) % 2**32, (m >> 40) % 2**32))
        m >>= 72
    require(m == 0 and weights == [(0, 4294967294, 4201264413), (2, 2069718246, 1906803988),
                                   (3, 2969054235, 3225671373)], "example weights")
    scores = [tuple(map(int, a)) for a in re.findall(
        r"theorem (?:original|changed) : scores [^\n]*=\s*\((-?\d+), (-?\d+), (-?\d+)\)", txt)]
    require(len(scores) == 2 and min(scores[0]) > 0 and max(scores[1]) < 0, "sample signs")
    signs = re.search(r"def signs : List Sign :=\s*\[(.*?)\]", txt, re.S)[1]
    require(re.sub(r"\s", "", signs) ==
            "(a841.select4).lo,(a841.select1).hi,(a841.select3).hi,(a1355.select6).lo,(a1355.select5).hi",
            "sample assumptions")
    require("theorem original_closes : Closed 6 .first signs" in txt, "sample statement")
    s = r"\newcommand{\leafcode}{%s}" % n + "\n"
    s += r"\newcommand{\weightrows}{" + "".join(
        r"$%d$ & $%s$ & $%s$\\" % (i, num(a), num(b)) for i, a, b in weights) + "}\n"
    s += r"\newcommand{\scorerows}{" + "".join(
        r"$L_%d$ & $%d$ & $%d$\\" % (i, a, b) for i, (a, b) in enumerate(zip(*scores))) + "}\n"
    return s


def replay():
    """空环境重放的状态，只按档案里实际存在的记录来写。"""
    final = REPLAY / "verified.log"
    if final.exists():
        log = final.read_text(encoding="utf-8")
        require("23 fresh branch replays plus ordinary top replay" in log and
                "All requested record checks passed" in log, "incomplete branch records")
        text = (r"附加重放已完成。归约部分和 $22$ 个角带各自用 \mono{leanchecker --fresh} 从空环境重放，"
                r"另在导入环境中重放了顶层模块，并从空环境核对了拼接蕴含式。"
                r"分支重放复用 Lean 自己的内核；没有做“整个项目一次送入空环境”的重放。")
        flag, note = "", "它在关键文件、角带、记录或计数不一致时以非零状态退出。"
    else:
        done = set()
        stage = REPLAY / "first-stage"
        for log in sorted(stage.glob("branches*.log")):
            for a in re.findall(r"end Hepta\.Dual(\d\d)Join seconds [\d.]+ exit 0", log.read_text()):
                require((stage / "replay" / f"Hepta.Dual{a}Join.log").is_file(), f"record {a}")
                done.add(int(a))
        six = stage / "fresh6.log"
        if six.is_file() and re.search(r"replaying Hepta\.Dual06Join with --fresh\n.*exit 0",
                                       six.read_text()):
            done.add(6)
        require(done and done <= set(range(22)), "replay records")
        text = (r"档案里目前收有 $%d$ 个角带（第 %s 号）的空环境重放记录，全部通过。"
                r"其余 $%d$ 个角带和归约部分的重放记录还没有收入档案，"
                r"所以这里不把它们算作已通过。"
                % (len(done), "、".join(str(a) for a in sorted(done)), 22 - len(done)))
        flag = " --local-only"
        note = (r"在全部分支重放的记录收齐之前，需要加上 \mono{--local-only}，"
                r"它跳过第二次构建和分支重放的档案。脚本在文件、角带、记录或计数不一致时以非零状态退出。")
    return (r"\newcommand{\replaystatus}{" + text + "}\n"
            + r"\newcommand{\archiveflag}{" + flag + "}\n"
            + r"\newcommand{\archivenote}{" + note + "}\n")


def references():
    """正文提到的模块和文件必须真实存在。"""
    tex = "".join((HERE / a).read_text(encoding="utf-8") for a in SOURCES)
    for mod in sorted(set(re.findall(r"\\(?:mono|code)\{([A-Z][A-Za-z0-9]+)\}", tex))):
        require(mod in NOT_MODULES or (ROOT / f"formal/Hepta/{mod}.lean").is_file(), "module " + mod)
    for path in sorted(set(re.findall(r"\\mono\{((?:formal|checkpoint)/[^}]+)\}", tex))):
        require((ROOT / path).exists(), "path " + path)
    for name in ("formal/GoalCheck.lean", "formal/Audit.lean", "核验记录.md",
                 "checkpoint/阅读索引.md", "checkpoint/replay/角带六样例.md"):
        require((ROOT / name).exists(), "path " + name)
    goal = (ROOT / "checkpoint/final-goal.log").read_text(encoding="utf-8")
    require("Hepta.not_five : ¬Hepta.Five 7" in goal and
            "Hepta.not_five_of_dual Hepta.Offset.Dual.all_closed" in goal and
            "'Hepta.not_five' depends on axioms: [propext, Classical.choice, Quot.sound]" in goal,
            "goal record")


def build(work, output):
    references()
    (work / "data.tex").write_text(table() + example() + replay(), encoding="utf-8")
    for a in SOURCES:
        shutil.copyfile(HERE / a, work / a)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1798466400", FORCE_SOURCE_DATE="1", TZ="UTC")
    for _ in range(3):
        p = subprocess.run(["xelatex", "-no-shell-escape", "-halt-on-error",
                            "-interaction=nonstopmode", "book.tex"], cwd=work, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode:
            raise RuntimeError(p.stdout.decode(errors="replace")[-2400:])
    log = (work / "book.log").read_text(errors="replace")
    bad = re.findall(r"^.*(?:Overfull|Missing character|undefined|multiply.defined|"
                     r"destination.+not found|Rerun to get).*$", log, re.M)
    require(not bad, "check TeX log:\n" + "\n".join(bad[:12]))
    output.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(work / "book.pdf", output)
    pages = re.search(r"Output written on book\.pdf \((\d+) pages", log)
    print(f"{pages[1] if pages else '?'} pages")
    print(sha256(output.read_bytes()).hexdigest(), output)


def main():
    cli = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    cli.add_argument("--output", type=Path, default=HERE / (TITLE + ".pdf"))
    cli.add_argument("--work", type=Path, help="使用一个空目录并保留中间文件")
    a = cli.parse_args()
    if a.work:
        a.work.mkdir(parents=True, exist_ok=True)
        require(not any(a.work.iterdir()), "work directory must be empty")
        build(a.work.resolve(), a.output.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            build(Path(tmp), a.output.resolve())


if __name__ == "__main__":
    main()
