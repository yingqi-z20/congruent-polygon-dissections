"""Typeset the reviewed proof. Run from any directory with Python 3.10+."""
from pathlib import Path
import argparse
import csv
import os
import re
import shutil
import subprocess
import tempfile
from hashlib import sha256

import diagrams
import textmaps
from pypdf import PdfReader


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REPLAY = ROOT / "checkpoint/replay"
TITLE = "正七边形全等五分不可行的形式化证明"


def require(b, message):
    if not b:
        raise ValueError(message)


def rows(path):
    with path.open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def table(work):
    src = rows(REPLAY / "leaf-apple.log")
    ref = rows(ROOT / "checkpoint/dual/counts.csv")
    require(len(src) == 22 and len(ref) == 23 and ref[-1]["sector"] == "all", "sector count")
    maxleaf = max(int(a["leaves"]) for a in src)
    lines = []
    for j, row in enumerate(src):
        require(int(row["sector"]) == j and all(row[k] == v for k,v in ref[j].items()),
                f"disagreement in sector {j}")
        b, f, r, c, total = [int(row[k]) for k in ("B", "F", "R", "C", "leaves")]
        require(total == r + c == b + f + 1, f"tree identity {j}")
        s = " & ".join([f"{j:02d}"] + [f"{n:,}" for n in (b,f,r,c,total)])
        bars = [r"{\color{%s}\rule{%0.3fpt}{6.6pt}}" % (col, 102 * n / maxleaf)
                for col, n in (("teal",r), ("edge",c))]
        lines.append(s + " & " + "".join(bars) + r"\\")
    for k,expected in {"B":1024539,"F":614973,"C":217609,"R":1421925,"leaves":1639534,
                       "rays":3873207,"terms":19622069,"blocks":57687,"reuse":721919}.items():
        require(sum(int(a[k]) for a in src) == expected, k)
        if k in ref[-1]:
            require(int(ref[-1][k]) == expected, k)
    lines.append(r"\midrule")
    lines.append(r"\key{合计} & " + " & ".join(r"\textbf{%s}" % format(int(ref[-1][k]),",")
                  for k in ("B","F","R","C","leaves")) + r" & \\")
    (work / "tabl.tex").write_text(r"\newcommand{\numrows}{%"+"\n"+"\n".join(lines)+"%\n}\n",encoding="utf-8")


def example():
    txt = (REPLAY / "ActualLeaf.lean").read_text(encoding="utf-8")
    n = int(re.search(r"def code\s*:.*?:=\s*(\d+)",txt)[1])
    m = n >> 4
    weights = []
    for _ in range(n % 16):
        weights.append((m % 256, (m >> 8) % 2**32, (m >> 40) % 2**32))
        m >>= 72
    require(m == 0 and weights == [(0,4294967294,4201264413),(2,2069718246,1906803988),
                                  (3,2969054235,3225671373)], "example weights")
    scores = [tuple(map(int,a)) for a in re.findall(
        r"theorem (?:original|changed) : scores [^\n]*=\s*\((-?\d+), (-?\d+), (-?\d+)\)", txt)]
    require(len(scores) == 2 and min(scores[0]) > 0 and max(scores[1]) < 0, "sample signs")
    s = r"\newcommand{\leafcode}{%s}" % n + "\n"
    s += r"\newcommand{\weightrows}{" + "".join(
        r"$%d$ & %s & %s\\" % (i,format(a,","),format(b,",")) for i,a,b in weights) + "}\n"
    s += r"\newcommand{\scorerows}{" + "".join(
        r"$%s$ & $%d$ & $%d$\\" % (l,a,b) for l,a,b in zip("LMR",*scores)) + "}\n"
    return s


def prepare(work):
    table(work)
    state = example()
    final = REPLAY / "verified.log"
    if final.exists():
        log = final.read_text(encoding="utf-8")
        require("23 fresh branch replays plus ordinary top replay" in log and
                "All requested record checks passed" in log, "incomplete branch records")
        text = (r"附加重放已完成。基础归约和二十二个角带各以 \mono{leanchecker --fresh} 从空环境重放，"
                r"另在导入环境中重放顶层，并从空环境核对\refp{join}{拼接蕴含式}。"
                r"分支重放复用 Lean 自己的内核，未做全库单次空环境重放。")
        opt = ""
    else:
        text = (r"本版附有本机核对结果，未附完整的分支空环境重放记录。"
                r"附加重放的目标是基础归约及二十二个角带。"
                r"此项核查复用 Lean 自己的内核，主定理的构建已通过。")
        opt = r"\mono{ --local-only}"
    state += r"\newcommand{\replaystatus}{" + text + "}\n"
    state += r"\newcommand{\archiveopt}{" + opt + "}\n"
    (work / "state.tex").write_text(state,encoding="utf-8")
    diagrams.draw(work)
    tex = (HERE / "review.tex").read_text(encoding="utf-8")
    require(tex.count(r"\chapterp{") == 19, "chapters")
    for mod in re.findall(r"\\mono\{([A-Z][A-Za-z0-9]+)\}",tex):
        require(mod in {"Init","On","Off"} or (ROOT / f"formal/Hepta/{mod}.lean").is_file(),mod)
    (work / "review.tex").write_text(tex,encoding="utf-8")


def check(pdf):
    require(len(textmaps.verify(pdf)) == 20, "text pages")
    reader = PdfReader(str(pdf), strict=True)
    require(len(reader.pages) == 20 and reader.metadata.title == TITLE, "PDF metadata or pages")
    require(len(reader.outline) == 20, "outline")
    for j,b in enumerate(reader.outline):
        require(reader.get_destination_page_number(b) == j, b.title)
    pages = {n: reader.get_destination_page_number(d) for n,d in reader.named_destinations.items()}
    links = []
    for j,p in enumerate(reader.pages):
        require(abs(float(p.mediabox.width)-595.28) < .2 and
                abs(float(p.mediabox.height)-841.89) < .2, "paper")
        ls = []
        for ann in p["/Annots"]:
            a = ann.get_object()
            require(a["/Subtype"] == "/Link" and a["/A"]["/S"] == "/GoTo", "unexpected action")
            label = str(a["/A"]["/D"])
            require(label in pages and pages[label] in range(20),label)
            ls.append(pages[label])
        require(1 in ls, f"no link to contents on page {j+1}")
        if j == 1:
            require(set(range(2,20)) <= set(ls), "contents links missing")
        links += ls
    print(f"Checked 20 A4 pages, 20 outline entries, {len(links)} internal links")


def build(work,output):
    prepare(work)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1798466400", FORCE_SOURCE_DATE="1", TZ="UTC")
    for _ in range(2):
        p = subprocess.run(["xelatex","-no-shell-escape","-halt-on-error",
                            "-interaction=nonstopmode","review.tex"],cwd=work,env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode:
            raise RuntimeError(p.stdout.decode(errors="replace")[-1600:])
    log = (work / "review.log").read_text(errors="replace")
    require(not re.search(r"Overfull|Missing character|undefined references|destination.+not found",log),
            "check TeX log")
    doc = work / "review.pdf"
    textmaps.attach(doc)
    check(doc)
    output.parent.mkdir(parents=True,exist_ok=True)
    if doc != output:
        shutil.copyfile(doc, output)
    print(sha256(output.read_bytes()).hexdigest(),output)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output",type=Path,default=HERE/(TITLE+".pdf"))
    cli.add_argument("--work",type=Path,help="use an empty directory and keep intermediate files")
    a = cli.parse_args()
    if a.work:
        a.work.mkdir(parents=True,exist_ok=True)
        require(not any(a.work.iterdir()),"work directory must be empty")
        build(a.work.resolve(),a.output.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            build(Path(tmp),a.output.resolve())


if __name__ == "__main__":
    main()
