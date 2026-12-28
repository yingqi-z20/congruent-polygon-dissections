"""核对导读中的书签、链接目标、题号与数据。需要 pypdf。"""
from pathlib import Path
from pypdf import PdfReader
import csv
import re

if not __debug__:
    raise RuntimeError("请保留断言")
root = Path(__file__).resolve().parents[1]
pdf = PdfReader(root / "output/pdf/正多边形等分研究导读.pdf")
assert len(pdf.pages) == len(pdf.outline) == 8
assert [pdf.get_destination_page_number(b) for b in pdf.outline] == list(range(8))
page_no = {p.indirect_reference.idnum:i for i,p in enumerate(pdf.pages,1)}
pages = [page.extract_text() for page in pdf.pages]
assert all("�" not in text and len(text)>120 for text in pages)
assert all(x in pages[5].replace("\n","") for x in ("1,548", "1,733", "1,097", "11 个邻域", "不可能性证明稿", "1,120", "188 个顶点集合", "八轮后未决记录为零", "replay13.py"))
assert "298,344,016" in pages[4] and "Hepta.not_five" in pages[4] and "Lean" in pages[4]
with (root/"题表.csv").open(encoding="utf-8-sig") as f:
    table = list(csv.reader(f))[1:]
pairs = [(int(x),int(y)) for x,y in re.findall(r"^\((\d+), (\d+)\)$",pages[2],re.M)]
positive = [r for r in table if r[3] in ("精确坐标","存在性证明稿")]
assert pairs == [(int(r[0]),int(r[1])) for r in positive] and len(pairs) == 30
for r in positive:
    a,b = r[:2]
    desc = pages[2].split(f"({a}, {b})\n",1)[1].split("\n(",1)[0].splitlines()
    assert desc[:3] == ["坐标" if r[3]=="精确坐标" else "存在性稿",
                        "保向" if "只需" in r[5] else "可反射",r[7].rsplit("/",1)[0]]
    assert ("是" in desc) == (r[4]=="首版六例")
targets = {}
for row in table:
    n,k = map(int,row[:2])
    if row[2] == "表外":
        continue
    dest = {"精确坐标":4, "存在性证明稿":3, "不可能性证明稿":6, "Lean 已证明不可分":5,
            "未解有记录":7}.get(row[3])
    if dest:
        targets[n,k] = dest
assert len(targets) == 61
mapped,web = {},[]
internal = 0
for i,page in enumerate(pdf.pages,1):
    w,h = map(float,(page.mediabox.width,page.mediabox.height))
    dests = []
    for ref in page["/Annots"]:
        a = ref.get_object()
        x,y,u,v = map(float,a["/Rect"])
        assert 0 <= x < u <= w and 0 <= y < v <= h
        if "/Dest" not in a:
            assert i == 8 and a["/A"]["/S"] == "/URI"
            web.append(a["/A"]["/URI"])
            continue
        target = page_no[a["/Dest"][0].idnum]
        internal += 1
        if i == 2 and target!=1:
            n = 3+round((h-(v+y)/2-185)/16.15)
            k = 1+round(((x+u)/2-70)/16.15)
            assert (n,k) not in mapped
            mapped[n,k] = target
        else:
            dests.append(target)
    assert dests == (list(range(2,9)) if i==1 else [1])
assert internal==75 and mapped==targets
assert len(set(web))==len(web)==3 and all(s.startswith("https://") for s in web)
assert "https://github.com/yingqi-z20/congruent-polygon-dissections" in web
print("PDF 核对通过，8 页、8 枚书签、75 条内部链接（含 61 个题格）和 3 条外部链接。")
print("30 个正例的题号、证据类型、定向、目录及本项目首版标记均与题表相符。")
