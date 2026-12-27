"""从题表基线、正面证书索引和指定的待解断点生成按题号查询的清单。仅用标准库。"""
from pathlib import Path
from collections import Counter
import csv
import json
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from 复核 import index

# 2026-12-27 项目首版列出的六个实例，README.md Git blob
# a19fa8f4bf60c629d72e9888b6987e3edadfb61f。论坛另提到 (15,25)。
snapshot = {(10,14),(12,14),(9,24),(10,24),(15,40),(21,56)}
seven = (7,5)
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
    assert base[seven]=="unknown" and seven not in proofs and seven not in partial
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
                gap = "坐标已验。多边形数未作最小化。"
                src.extend(place+"/"+q for q in ("index.html","polygons.txt","check.py"))
            else:
                status = "存在性证明稿"
                motion = "只需旋转和平移" if item["motions"]=="direct" else "允许反射"
                note = f"手稿主张可分。{motion}。附精确权重证书。"
                gap = "仍需审阅一般引理和实例推导。未展开最终原型的全部坐标。"
                src.extend(place+"/"+name for name in item["checks"].split())
            command = f"python3 -B 复核.py {n},{k}"
        elif pair==seven:
            status = "不可能性证明稿"
            note = "反例必须有对称伙伴。手稿分别排除旋转与反射两支。"
            gap = "待独立审阅共同归约、秩界、两分支衔接及计算。"
            src = ["oddsmall/分支总表.md","seven/证明.md","oddsmall/README.md"]
            command = "python3 -B seven/verify.py && python3 -B oddsmall/replay.py"
        elif old in ("yes","special","no"):
            assert pair not in partial
            status = "沿用起始表"
            # 表示出处，未声称对原表既有结果逐条重算。
            src = ["baseline/README.md"]
        elif pair in partial:
            note,gap,src = partial[pair]
            status = "未解有记录"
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
            '证据分为完整坐标、带精确有限证书的存在性证明稿、不可能性证明稿。所有统计只相对于[起始题表](baseline/README.md)，论证尚待独立审阅。', '',
            '“已列”指[项目首版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/3aafb5bdf28d62e597892eff96509c83c35f427c)收录的六个实例。“提及”指[论坛](https://chaoli.club/index.php/12478)介绍本项目时还点名了该题。空格表示未按这两种情形标记。']
    for extra in (False,True):
        main.extend(['','## 表外的存在性证明稿' if extra else '## 表内的构造与存在性证明稿','','| 边数 | 份数 | 证据 | 运动 | 首版及论坛记录 | 文件 |','|---:|---:|---|---|---|---|'])
        for n,k,old,status,pub,note,gap,path,others,cmd in data:
            if status not in ("精确坐标","存在性证明稿") or extra!=(old=="表外"):
                continue
            motion = "保向" if "只需" in note else "可反射"
            tag = "已列" if pub=="首版六例" else "提及" if pub else " "
            links = [f"[主文]({path})"]
            names = {"index.html":"交互图","polygons.txt":"坐标","check.py":"核验","verify.py":"权重","routes.py":"路径"}
            for f in others.split(" | "):
                links.append(f"[{names[Path(f).name]}]({f})")
            main.append(f"| {n} | {k} | {status} | {motion} | {tag} | {' · '.join(links)} |")
    main.extend(['','## 表内的不可能性证明稿','',
         '正七边形五等分的[分支总表](oddsmall/分支总表.md)列出共同归约、[旋转分支](seven/证明.md)和[反射分支](oddsmall/README.md)的依赖。请特别审阅端点矩阵秩下界、有限阶到大阶的衔接、局部约束和区间误差。', '',
         '## 复算及适用范围','',
         '在项目根目录运行 <code>python3 -B 复核.py 9,21 10,14</code> 重算两例。去掉实例参数会运行全部 30 组正面证书。不要关闭 Python 断言。每个权重证书仍要结合主文和[共同引理](families/README.md)阅读。','',
         '返回[项目导读](README.md)，或查看[未解问题](未解问题.md)。',''])
    (root/"证明目录.md").write_text("\n".join(main),encoding="utf-8")


def open_table(data):
    main = ["# 未解问题与续研入口","",
        "按 **边数 n、份数 k** 找题。表内先看下方有专项材料的 32 题，再看全量清单。表外另有正六边形 37 份的条件构造。仅凭候选失败、特定模型排除或搜索提前终止，都无法判定原题无解。","",
        "按本轮证明稿暂时归类，起始表未定的 542 格中，28 格有正面论证，1 格有不可能性证明稿，余 513 格。若希望把仍需审查的反证一起列入讨论，另看[正七边形五等分](oddsmall/分支总表.md)。","",
        "[表内 513 格 CSV](待解.csv) · [全表和表外记录](题表.csv) · [具体证明目录](证明目录.md) · [项目导读](README.md)","",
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
    assert len(open_rows)==513 and len(data)==843
    assert sum(1 for r in open_rows if r[3]=='未解有记录')==32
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
