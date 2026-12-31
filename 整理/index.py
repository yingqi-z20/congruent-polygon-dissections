"""从题表基线、正面证书索引和指定的待解断点生成按题号查询的清单。仅用标准库。"""
from pathlib import Path
from collections import Counter
import csv
from math import gcd
import json
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from 复核 import index

# 2026-12-27 项目首版列出的六个实例，README.md Git blob
# a19fa8f4bf60c629d72e9888b6987e3edadfb61f。论坛另提到 (15,25)。
snapshot = {(10,14),(12,14),(9,24),(10,24),(15,40),(21,56)}
seven, eleven, thirteen, seventeen = (7,5), (11,5), (13,5), (17,5)
original = {"yes":"已有构造","special":"已有特别构造","no":"已有反证","unknown":"未定","extra":"表外"}
columns = ("边数 n","份数 k","起始表","项目状态","首版及论坛记录","已得结果","待核对或未解决处","入口","补充文件","复算命令")


def notes():
    data = {}
    with (root/"整理"/"断点.tsv").open(encoding="utf-8") as f:
        rows = csv.reader(f, delimiter="\t")
        next(rows)
        for n,k,text,gap,src in rows:
            pair = int(n),int(k)
            assert pair not in data
            data[pair] = (text,gap,src.split())
    return data


def catalogue():
    base,proofs = index()
    assert snapshot<=proofs.keys()
    partial = notes()
    assert not (proofs.keys()&partial.keys())
    for key in (seven,eleven,thirteen,seventeen):
        assert base[key]=="unknown" and key not in proofs and key not in partial
    for pair in sorted(set(base) | set(proofs) | set(partial)):
        n,k = pair
        old = base.get(pair,"extra")
        src = []
        command = gap = note = ""
        pub = "首版六例" if pair in snapshot else "论坛提及" if pair==(15,25) else ""
        if pair in proofs:
            item = proofs[pair]
            place = item["directory"]
            src = [place+"/"+item["proof"]]
            if item["kind"]=="coordinates":
                status = "精确坐标"
                count,vertices = {10:(795,2629),12:(627,2274)}[n]
                note = f"可分。原型由 {count} 个简单多边形表示，共 {vertices} 个顶点记录。"
                note += f" Lean 已验证每份用 {1039 if n==10 else 1020} 个非退化闭三角形的分割。"
                gap = "坐标已验。多边形数未作最小化。"
                src.extend(place+"/"+q for q in ("index.html","polygons.txt","check.py"))
                src.append("formal/Poly/Coordinates.lean")
            else:
                status = "存在性证明稿"
                motion = "只需旋转和平移" if item["motions"]=="direct" else "允许反射"
                note = f"手稿主张可分。{motion}。附精确权重证书。"
                gap = "仍需审阅一般引理和实例推导。未展开最终原型的全部坐标。"
                src.extend(place+"/"+name for name in item["checks"].split())
            command = f"python3 -B 复核.py {n},{k}"
            if pair==(9,24):
                status = "Lean 已证明可分"
                note = "正九边形可分成 24 个全等部分。Lean 已验证权表、配对、路径、取整和闭集分割。允许反射。"
                gap = "没有列出原型的所有顶点，也未判定能否省去反射。"
                src.extend(["existence/Existence/Nine.lean","existence/README.md"])
                command = "cd existence && lake exe cache get && lake env python3 -B tools/verify.py -j 1 --replay"
            if pair in {(10,16),(10,18),(10,28),(15,16),(30,26)}:
                gap += " 在全库重算前，请按复核说明导入 five-positive.zip 中的网格。"
                src.append("复核记录/续研/README.md")
        elif pair==seven:
            status = "Lean 已证明不可分"
            note = "Lean 已证明 Hepta.not_five，允许整份翻面、不连通和孔洞。"
            gap = "基础归约和 22 个角带已分别通过空环境重放，顶层为普通重放。适用范围和复核方法见新版 PDF 第 3、18 至 20 页。"
            src = ["output/pdf/正七边形全等五分不可行的形式化证明.pdf","heptagon5/README.md","heptagon5/formal/Hepta/DualAll.lean","heptagon5/formal/GoalCheck.lean","heptagon5/核验记录.md","output/pdf/正七边形全等五分的证明详解.pdf"]
            command = "cd heptagon5/formal && export LEAN_NUM_THREADS=1 && lake exe cache get && lake build Hepta && lake env lean GoalCheck.lean && lake env lean Audit.lean"
        elif pair==eleven:
            status = "不可能性证明稿"
            note = "手稿分别排除旋转伙伴和反射伙伴的各类放置。正中心末两组共 1,548 条角域记录，零未决。"
            gap = "待独立审阅共同归约、引用的角度分类、轨道递推及整数区间检验。"
            src = ["output/pdf/正十一边形的全等五分.pdf","five/十一边形.md","复核记录/十一边形/README.md","five/review/严谨复核.md","five/positive/证明.md","five/positive/logs/trace.tsv","five/replay11.py"]
            command = "python3 -B five/replay11.py --jobs 2 --out /tmp/undecagon-full"
        elif pair==thirteen:
            status = "不可能性证明稿"
            note = "手稿主张正十三边形不能全等五分。允许反射、不连通及孔洞。等差角的 1,120 个角带和混合非等差角的 188 个顶点集合均无未决。"
            gap = "计算机辅助证明稿，仍需独立审阅共同归约、方向判据、整数步引理与连续参数检验。"
            src = ["output/pdf/正十三边形的全等五分.pdf","five/十三边形.md","复核记录/十三边形/README.md","five/thirteen/复核说明.md","five/thirteen/等差角.md","five/thirteen/混合型.md","five/thirteen/整数步.md","five/thirteen/计算说明.md","five/replay13.py"]
            command = "python3 -B five/replay13.py --jobs 8 --out /tmp/p13-full"
        elif pair==seventeen:
            status = "不可能性证明稿"
            note = "正十七边形的全等五分反证稿通过项目内独立复核。1,952 个等差角带全部重算，混合型末段已交叉检验。"
            gap = "六阶实位移和混合型中间轮次只做抽查。尚未全程形式化或经同行评审。"
            src = ["five/十七边形.md","five/seventeen/独立复核.md","复核记录/十七边形/独立复核/README.md","复核记录/十七边形/README.md","VERIFICATION.md"]
            command = "python3 -B five/seventeen/review/coverage.py --fresh 复核记录/十七边形/独立复核/ap.txt"
        elif old in ("yes","special","no"):
            assert pair not in partial
            status = "沿用起始表"
            # 表示出处，未声称对原表既有结果逐条重算。
            src = ["baseline/README.md"]
        elif pair in partial:
            note,gap,src = partial[pair]
            status = "未解有记录"
            if pair == (9,5):
                command = "python3 -B five/nine/replay.py logs basic"
            if pair == (19,5):
                command = "python3 -B five/nineteen/audit.py"
            if pair == (3,7):
                command = "python3 -B triangle7/general/position_check.py full"
            if pair == (23,5):
                command = "python3 -B five/twentythree/audit.py"
            if pair == (29,5):
                command = "python3 -B audit/prime31.py"
        else:
            status = "未解"
            if k==6 and n%2 and n%3:
                note = "一般必要条件要求缩短直径且混用两种定向。"
                src = ["pent6/README.md"]
            elif n%2 and n>=5 and 2*n%k:
                note = "一般必要条件要求每份直径小于母图直径。"
                src = ["pent6/直径.md"]
            elif n==6:
                note = "已有折带及平行四边形等受限模型的研究。"
                src = ["hexagon/README.md"]
            elif n==3:
                note = "已有非平方份数的对称伙伴必要条件。"
                src = ["triangle_more/result/partners.md"]
            gap = "本次没有该格的一般解答。"
        if n==12 and k in (15,21,27):
            note = "外部已有可分性证明稿。详见 baseline/README.md 的欧拉函数条件。"
            gap = "本项目未独立复核该外部证明，保留在本地待解清单。"
            src = ["baseline/README.md"]
        # The public upstream table at 7d051b8, cross-checked cell by cell in audit/table31.py.
        if status.startswith("未解") and old=="unknown" and (gcd(n,k)>1 or pair==(5,6)):
            note = (note + " 上游题表另列可分候选，待核。").strip()
            if "baseline/README.md" not in src:
                src.append("baseline/README.md")
        if old in ("yes","special") and ((n%4==2 and 2*k==3*n) or (n%6==0 and 3*k==5*n)):
            note = "沿用起始表的已知结果。另附整份放置、坐标导出和离线交互图。"
            src += ["concrete/sector_examples/README.md","concrete/sector_examples/index.html"]
        assert all((root/x).exists() for x in src), (pair,src)
        row = [n,k,original[old],status,pub,note,gap,src[0] if src else ""," | ".join(src[1:]),command]
        yield row


def save_csv(name,data):
    with (root/name).open("w",encoding="utf-8-sig",newline="") as f:
        out = csv.writer(f,lineterminator="\r\n")
        out.writerow(columns)
        out.writerows(data)


def proof_table(data):
    main = ['# 具体题目的证明目录', '',
            '每份为有限个非退化闭多边形的并，允许不连通、孔洞和反射。标注“保向”时只需旋转和平移。标注“可反射”时，没有断言反射必需。', '',
            '证据分为完整坐标、Lean 存在性证明、带精确有限证书的存在性证明稿、Lean 形式化反证和计算机辅助反证稿。所有统计只相对于[起始题表](baseline/README.md)，论证尚待独立审阅。', '',
            '“已列”指[项目首版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/3aafb5bdf28d62e597892eff96509c83c35f427c)收录的六例。“提及”指[论坛](https://chaoli.club/index.php/12478)介绍本项目时还点名了该题。空格表示未按这两种情形标记。']
    for extra in (False,True):
        main.extend(['','## 表外的存在性证明稿' if extra else '## 表内的构造与存在性证明','','| 边数 | 份数 | 证据 | 运动 | 首版及论坛记录 | 文件 |','|---:|---:|---|---|---|---|'])
        for n,k,old,status,pub,note,gap,path,others,cmd in data:
            if status not in ("精确坐标","Lean 已证明可分","存在性证明稿") or extra!=(old=="表外"):
                continue
            motion = "保向" if "只需" in note else "可反射"
            tag = "已列" if pub=="首版六例" else "提及" if pub else " "
            links = [f"[主文]({path})"]
            names = {"Nine.lean":"Lean 证明","Coordinates.lean":"Lean 证明","README.md":"复核说明","index.html":"交互图","polygons.txt":"坐标","check.py":"核验","verify.py":"权重","routes.py":"路径"}
            for f in others.split(" | "):
                links.append(f"[{names[Path(f).name]}]({f})")
            main.append(f"| {n} | {k} | {status} | {motion} | {tag} | {' · '.join(links)} |")
    main.extend(['','## 表内的五等分反证','',
         '正七边形五等分已有无条件的 Lean 证明，见[图文版](output/pdf/正七边形全等五分不可行的形式化证明.pdf)、[总定理](heptagon5/formal/Hepta/DualAll.lean)与[核验说明](heptagon5/核验记录.md)。早期[分支总表](oddsmall/分支总表.md)列出旧稿中[旋转分支](seven/证明.md)和[反射分支](oddsmall/README.md)的依赖。', '',
         '正十一边形五等分见[合编本](output/pdf/正十一边形的全等五分.pdf)、[定理 40](five/十一边形.md)和[复核记录](复核记录/十一边形/README.md)。[正中心末两组](five/positive/证明.md)给出最后的投影界、轨道递推与边界点检验，附[逐行核验表](five/positive/logs/trace.tsv)和[全链复算程序](five/replay11.py)。', '',
         '正十三边形五等分见[合编本](output/pdf/正十三边形的全等五分.pdf)、[定理 41](five/十三边形.md)、[复核说明](five/thirteen/复核说明.md)和[重算记录](复核记录/十三边形/README.md)。本次补全[等差角的方向检验](five/thirteen/等差角.md)和[混合非等差型](five/thirteen/混合型.md)的全部分组，附[全链复算程序](five/replay13.py)。', '',
         '正十七边形五等分的[反证稿](five/十七边形.md)通过[项目内独立复核](five/seventeen/独立复核.md)，另有[核验记录与命令](复核记录/十七边形/独立复核/README.md)。新稿与早期 PDF 的区别见[发布复核](VERIFICATION.md)。','',
         '另附[12 个扇区实例](concrete/sector_examples/README.md)，可导出全部坐标。它们与上表 35 项分列。','',
         '## 待核的初稿','',
         '正十九边形五等分见[初稿](five/十九边形.md)、[末轮排除](five/nineteen/末轮.md)、[原始记录](复核记录/十九边形/README.md)和[发布复核](VERIFICATION.md)。计算无未决，几何归约与程序仍需独立审阅。本题留在未解清单。','',
         '[正二十三边形](five/二十三边形.md)和[正二十九边形](five/二十九边形.md)也有各分支汇合的初稿。已核对[覆盖记录](audit/prime31.txt)并重放混合型末轮。两题仍待独立复核，见[复核范围](VERIFICATION.md)。','',
         '## 复算及适用范围' ,'',
         '在项目根目录运行 <code>python3 -B 复核.py 9,21 10,14</code> 重算两例。去掉实例参数会运行全部 35 组正面证书。新增五题须先按[复算说明](复核记录/续研/README.md)导入网格。不要关闭 Python 断言。每个权重证书仍要结合主文和[共同引理](families/README.md)阅读。','',
         '返回[项目导读](README.md)，或查看[未解问题](未解问题.md)。',''])
    (root/"证明目录.md").write_text("\n".join(main),encoding="utf-8")


def open_table(data):
    main = ["# 未解问题与续研入口","",
        "按 **边数 n、份数 k** 找题。表内先看下方有专项材料的 27 题，再看全量清单。表外另有正六边形 37 份的条件构造。仅凭候选失败、特定模型排除或搜索提前终止，都无法判定原题无解。","",
        "按本轮证明稿暂时归类，起始表未定的 542 格中，33 格有正面论证，1 格有 Lean 反证，3 格有计算机辅助反证稿，余 505 格。[正七边形五等分](output/pdf/正七边形全等五分不可行的形式化证明.pdf)已由 Lean 核验，[正十一边形五等分](five/十一边形.md)、[正十三边形五等分](five/十三边形.md)和[正十七边形五等分](five/十七边形.md)有计算机辅助证明稿，尚待独立审阅。","",
        "[表内 505 格 CSV](待解.csv) · [全表和表外记录](题表.csv) · [具体证明目录](证明目录.md) · [项目导读](README.md)","",
        "**外部更新。** 此处统计本项目的工作进度。[上游题表](baseline/README.md)在这 505 格中列有 97 项待核可分候选（含正十二边形 15、21、27 等分），另列一项不可分候选，引用本项目正十九边形五分初稿。均保留原有分类。","",
        "**[yingqi-z20 的素数边猜想](CONJECTURE.md)**　对任意整数 $k>4$ 和素数 $p>k$，正 $p$ 边形都不能全等 $k$ 分。原五分猜想是 $k=5$ 的特例。推广后新增的最小问题是 $(7,6)$。表内 $4<k<p$ 的 84 格中，仍有 80 格列为未解。","",
        "## 有专项材料的题目","",
        "主文和补充材料都用项目相对路径。零一分割指每个位置或每条边只能选或不选。有符号解、近似解与正实流各自的作用见[一般引理导读](families/README.md)。","",
        "| (n,k) | 进展 | 尚缺 | 入口 |","|---|---|---|---|"]
    table = []
    for n,k,old,status,pub,note,gap,path,others,cmd in data:
        if status.startswith("未解") and old=="未定":
            table.append((n,k))
        if status!="未解有记录":
            continue
        links = [f"[主文]({path})"]
        for i,f in enumerate(others.split(" | ") if others else [],1):
            links.append(f"[补充{i}]({f})")
        row = f"| ({n},{k}){' 表外' if old=='表外' else ''} | {note} | {gap} | {' · '.join(links)} |"
        if old=="表外":
            extra = row
        else:
            main.append(row)
    main.extend([extra,'','## 表内未解题号全表','','加粗的份数有上面列出的专项记录。其余格子有些可应用一般必要条件，本轮没有逐格搜索。','','| 边数 | 未解格数 | 份数 k |','|---:|---:|---|'])
    focused = notes()
    for n in range(3,31):
        a = [f"**{k}**" if (n,k) in focused else str(k) for i,k in table if i==n]
        if a:
            main.append(f"| {n} | {len(a)} | {'、'.join(a)} |")
    main.extend(['','**范围说明。** 上表没有把渐近存在性定理套用到未给出显式阈值的小边数，也没有用模型内不可能性替代一般不可能性。没有记录仅表示本项目这份清单中无专项断点。',''])
    (root/"未解问题.md").write_text("\n".join(main),encoding="utf-8")


if __name__=="__main__":
    data = list(catalogue())
    open_rows = [r for r in data if r[3].startswith("未解") and r[2]=="未定"]
    assert len(open_rows)==505 and len(data)==843
    assert sum(1 for r in open_rows if r[3]=='未解有记录')==27
    assert {(r[0],r[1]) for r in data if r[3]=='不可能性证明稿'}=={eleven,thirteen,seventeen}
    assert [(r[0],r[1]) for r in data if r[3]=='Lean 已证明不可分']==[seven]
    assert [(r[0],r[1]) for r in data if r[3]=='Lean 已证明可分']==[(9,24)]
    save_csv("题表.csv",data)
    save_csv("待解.csv",open_rows)
    proof_table(data)
    open_table(data)
    template = (root/"整理"/"题表模板.html").read_text(encoding="utf-8")
    assert template.count("__ROWS__") == 1
    payload = json.dumps(data,ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c")
    (root/"题表.html").write_text(template.replace("__ROWS__",payload),encoding="utf-8")
    print(len(data),Counter(row[3] for row in data))
    print(len(open_rows),Counter(row[3] for row in open_rows))
