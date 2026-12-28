"""Typeset and verify the Chinese mathematical companion. Python 3.10+."""
import argparse
import csv
from dataclasses import dataclass
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from pypdf import PdfReader
import plates
import textmaps

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = "正七边形全等五分的证明详解"
SOURCE = ROOT/"证明详解.md"
REVIEW = ROOT/"checkpoint"/"replay"

PLATES = {
    (2,3):("intercept",.90,"母图边按单位长度归一。若另一个凸包在 $a$ 处开始接触，便从 $a$ 到 $t$ 得到更短的端点记录。"),
    (3,1):("seam",.85,"同一段内边被沿相反方向走过两次。两端的质量各自相消，留下母图的外边界。"),
    (8,2):("transfer",.88,"固定一个七次频率，四次传递后要回到同一对初值。图中 $P_j$ 为清分母后的矩阵，标量因子的四步乘积为一。"),
    (11,3):("modes",.93,"上两行各示一个中央窗口，橙色为两处奇异频率。每次将起点加六，模 42 得到底部所示的七对振幅。"),
    (17,1):("triangle",.83,"将三个带符号的单位向量首尾相接。和为零迫使三边等长，从同一起点看就两两相隔三分之一周。"),
    (21,1):("arc",.85,"左侧为方向与共轭归约。右侧放大相邻两方向之间的半步，最近方向距离至多 $\\pi/42$。"),
    (23,1):("vertices",.88,"顶点 1 的内角为 $5\\pi/7$。任一内向弦与负实轴夹角至多 $5\\pi/14$，因而水平深度至少是弦长的 $\\sin(\\pi/7)$ 倍。"),
    (29,3):("slots",.89,"两段允许的开区间与它们的周期延拓。相邻空隙长恰为 $2/7$ 周。开端点不能同时用来实现这个距离。"),
    (31,1):("orbit",.82,"左侧为绕 $c$ 的三点轨道。右图中 $d=(\\omega^2-1)e$。不变性使非零行和沿同一非零平移无限延续，与有界支撑矛盾。"),
    (33,2):("quad",.81,"正性检验的两种情形。右侧中间系数可以为负，严格判别式条件保证整段仍在横轴上方。两图为原理示意。")
}

def require(test, message):
    if not test:
        raise ValueError(message)

def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()

def one(text):
    return re.sub(r"([#%&_$\{\}])",r"\\\1",text).replace("¬",r"\ensuremath{\neg}").replace("~",r"\textasciitilde{}").replace("^",r"\textasciicircum{}")

def code(text):
    txt=one(text)
    if len(text)>13:
        txt=txt.replace("-",r"-\allowbreak{}").replace(".",r".\allowbreak{}").replace("/",r"/\allowbreak{}").replace(r"\_",r"\_\allowbreak{}")
    return r"\code{"+txt+"}"

def inline(text):
    items = re.split(r"(\$[^$\n]+\$|`[^`\n]+`|\*\*[^*\n]+\*\*)",text)
    out=[]
    for k,part in enumerate(items):
        if k%2==0:
            require(not any(a in part for a in ["$","**","`"]),part)
            out.append(one(part))
        elif part[0]=="`":
            out.append(code(part[1:-1]))
        elif part[0]=="*":
            out.append(r"\key{"+inline(part[2:-2])+"}")
        else:
            out.append(part)
    return ''.join(out)

@dataclass
class Chapter:
    num:str
    part:str
    title:str
    text:str
    refs:list
    @property
    def contents(self):
        return 1 if int(self.num)<22 else 2

def source():
    text=SOURCE.read_text(encoding="utf-8")
    known=set()
    for line in (REVIEW/"paths-apple.log").read_text().splitlines():
        row=line.split()
        if row and row[0]=="On":
            known.add((row[2],row[1].removeprefix("Hepta.")))
    require(len(known)==633,"unrecognized path list")
    part=None
    chapters=[]
    bits=re.split(r'(?m)^(# 第.+?编　.+|## [0-9]{2}　.+)$',text)
    for heading,content in zip(bits[1::2],bits[2::2]):
        if heading.startswith("# "):
            part=heading[2:]
            continue
        n,title=heading[3:].split("　",1)
        require(int(n)==len(chapters)+1 and part,(n,title))
        body,tail=content.split("**源码对读**　")
        refs=re.findall(r'\[`([^`\n]+)`\]\(formal/Hepta/([A-Za-z0-9_]+)\.lean\)',tail)
        require(refs and len(refs)==tail.count("](formal/Hepta/"),tail)
        for decl,mod in refs:
            require((decl,mod) in known,(n,decl,mod))
            require((ROOT/f"formal/Hepta/{mod}.lean").is_file(),mod)
        chapters.append(Chapter(n,part,title,body.strip(),refs))
    require(len(chapters)==36,"chapter count")
    require(sum(len(c.refs) for c in chapters)==174,"source reference count")
    require(len(set(c.part for c in chapters))==6,"parts")
    require(re.findall('(?m)^<a id="s([0-9]+)"></a>',text)==[c.num for c in chapters],"anchors")
    require(re.findall(r'\]\(#s([0-9]+)\)',text)==[c.num for c in chapters],"TOC")
    verify_tables(chapters)
    return chapters

def verify_tables(chapters):
    runs=(ROOT/"formal/Hepta/Run42.lean").read_text().split("def runs : List Run := [")[1].split("]")[0]
    actual=re.findall(r'⟨(true|false),(\d+)⟩',runs)
    expected=[("S" if b=="true" else "R",e) for b,e in actual]
    rows=[r for r in chapters[9].text.splitlines() if re.match(r"^\|\d+\|",r)]
    require(len(rows)==26 and len(expected)==104,"run count")
    for i,row in enumerate(rows):
        require(row.startswith(f"|{i}|") and re.findall(r'\$([RS])_\{(\d+)\}\$',row)
                ==expected[4*i:4*i+4],("wrong angles in row",i))
        how=("实直线" if (ROOT/f"formal/Hepta/Case{i:02d}.lean").exists() else
             "六次根轨道" if (ROOT/f"formal/Hepta/Join{i:02d}.lean").exists() else
             "三频组" if i in (19,22) else "三阶旋转簇")
        require(row.endswith(f"|{how}|"),("route",i,how))
    sample=(REVIEW/"角带六样例.md").read_text()
    sample_text=chapters[33].text
    example=sample_text.split("**复算左端的 $Y$ 列。**")[1].split("### 5")[0]
    rows=[[cell for cell in row[1:-1].split("|")] for row in sample_text.splitlines() if row.startswith("|")]
    weights={int(row[0]):int(row[1]) for row in rows if row[0].isdigit()}
    products=[u*int(next(r[4] for r in rows if r[0]==f"$A_{i}$")) for i,u in weights.items()]
    require(116*sum(map(abs,products))>100*int(next(r[1] for r in rows if r[0]=="$a$")),"Y loss")
    numbers=lambda s:re.findall(r"(?<![A-Za-z])[-]?\d{8,}",s)
    require(numbers(sample)==numbers(sample_text.replace(example,"")) and len(numbers(sample))>60,"sample")
    require(numbers(example)==[str(x) for x in products+[sum(products),sum(map(abs,products))]],"Y cancellation")
    data=list(csv.DictReader((REVIEW/"leaf-apple.log").read_text().splitlines()))
    rows=[[x.replace(",","") for x in r[1:-1].split("|")] for r in chapters[34].text.splitlines()
          if re.match(r"^\|(?:\d+|合计)\|",r)]
    require(len(rows)==23 and len(data)==22,"sector count")
    totals=[0]*5
    deepest=0
    for i,row in enumerate(data):
        values=[int(row[k]) for k in ("B","F","R","C","leaves")]
        depth=int(row["depth"])
        require(rows[i]==list(map(str,[i]+values+[depth])),f"sector {i}")
        require(values[0]+values[1]+1==values[2]+values[3]==values[4],f"tree {i}")
        totals=[x+y for x,y in zip(totals,values)]
        deepest=max(deepest,depth)
    require(rows[-1]==["合计"]+list(map(str,totals+[deepest])),"totals")
    require(totals==[1024539,614973,1421925,217609,1639534],"inventory")
    theorem="theorem not_five : ¬ Five 7 :=\n  not_five_of_dual Offset.Dual.all_closed"
    require(theorem in chapters[34].text and theorem in (ROOT/"formal/Hepta/DualAll.lean").read_text(),"theorem")

def contents(chapters):
    buf=[]
    for page,title in [(1,"从几何到共心"),(2,"从共心到结论")]:
        buf.append(r"\catalogtitle{"+str(page)+"}{"+title+"}")
        buf.append(r"\begingroup\setlength{\parskip}{1pt}\fontsize{11.4}{17.5}\selectfont")
        current=""
        for c in chapters:
            if c.contents!=page:continue
            if c.part!=current:
                current=c.part
                buf.append(r"\tocpart{"+current+"}")
            buf.append(r"\tocitem{"+c.num+"}{"+one(c.title)+"}")
        buf.append(r"\endgroup")
        if page==1:
            note=(r"\key{先分清三个阶数}\quad $m$ 是全部同向相对旋转的最小公周期。"
                  r"第 10 至 16 章只要求 42 为一个公周期。第 17 章起，$h$ 是反射伙伴以外三个位置的相对阶，$m=hq$。")
        else:
            buf.append(r"\par\vspace{9mm}{\sffamily\bfseries\color{teal}\fontsize{12.6}{17}\selectfont 按问题阅读}\par\vspace{1mm}"
                       r"{\fontsize{10.95}{17.5}\selectfont"
                       r"\hyperlink{c01}{定义}\quad 哪些形状算一份？\quad 从第 1 章的等价定义读到\hyperlink{c02}{第 2 章}的对称伙伴。\par"
                       r"\hyperlink{c06}{代数}\quad 为什么核维数会矛盾？\quad 对照第 6 章的下界和\hyperlink{c08}{第 8 章}的上界。\par"
                       r"\hyperlink{c32}{连续性}\quad 有限个整数怎样控制所有角度？\quad 连读第 32 章和\hyperlink{c33}{第 33 章}。\par"
                       r"\hyperlink{c36}{核验}\quad 哪些计算影响结论？\quad 第 36 章列出证明项、复核和搜索的关系。\par}")
            note=(r"\key{从结论往回读}\quad \hyperlink{c35}{第 35 章}说明总定理的拼接。"
                  r"\hyperlink{c34}{第 34 章}可以用整数乘加复算一片真实叶子。"
                  r"章末列出总定理实际依赖的声明，文件均以单题工程为基准。"
                  r"完整的消元式、证明项和证书请按文件名对读。")
        buf.append(r"\tocguide{"+note+"}")
    return "\n".join(buf)

def table(lines,n):
    vals=[[cell.strip() for cell in r[1:-1].split("|")] for r in lines]
    require(len(vals)>2 and all(len(row)==len(vals[0]) for row in vals),lines)
    spec=vals.pop(1)
    require(all(re.fullmatch(r':?-+:?',v) for v in spec),spec)
    align="".join("c" if x.startswith(":") and x.endswith(":") else "r" if x.endswith(":") else
                  "l" if j==0 else "c" for j,x in enumerate(spec))
    size="10.7" if n!=34 else "10.2"
    buf=[r"\begin{booktable}{"+align+"}{"+size+"}"]
    buf.append(" & ".join(r"\hdrrow{"+inline(v)+"}" for v in vals[0])+r"\\\midrule")
    for k,row in enumerate(vals[1:],1):
        if row[0]=="合计":buf.append(r"\midrule")
        if n in (10,35) and k%5==1 and k>1 and row[0]!="合计":
            buf.append(r"\addlinespace[1.2pt]")
        if k%2==1:buf.append(r"\rowcolor{paper}")
        buf.append(" & ".join(inline(v) for v in row)+r"\\")
    buf.append(r"\end{booktable}")
    return '\n'.join(buf)

def snippet(lines):
    buf=[]
    for line in lines:
        text=one(line.replace("\\","∷")).replace("∷",r"\textbackslash{}")
        buf.append(text.replace(" ",r"\ "))
    return r"\snippet{"+'\\\\\n'.join(buf)+'}'

def chapter(c,first,images):
    n=int(c.num)
    buf=[r"\clearpage",r"\renewcommand{\parttitle}{"+c.part+"}",
         r"\renewcommand{\headtitle}{"+c.num+r"\enspace "+one(c.title)+"}"]
    buf.append(r"\chapterfont")
    if n in (7,16,19,36):buf.append(r"\compacttext")
    toc=r"\hyperlink{toc"+str(c.contents)+"}{返回目录}"
    if n>1:toc+=r"\hspace{5mm}\hyperlink{c"+f"{n-1:02d}"+"}{上一章}"
    if n<36:toc+=r"\hspace{5mm}\hyperlink{c"+f"{n+1:02d}"+"}{下一章}"
    buf.append(r"\renewcommand{\nav}{"+toc+"}")
    if first:
        buf.append(r"\noindent\bkt{part"+c.num+"}{"+c.part+"}%")
    lines=c.text.splitlines()
    lead=lines[0]
    buf.append(r"\chtitle{"+c.num+"}{"+one(c.title)+"}{"+inline(lead)+"}")
    k=1
    sec=0
    def put_image():
        if (n,sec) not in PLATES:return
        name,scale,caption=PLATES[(n,sec)]
        images.append(name)
        buf.append(r"\plate{"+name+"}{"+str(scale)+r"}{\textcolor{teal}{\sffamily\bfseries 图 "+str(len(images))+r"}\enspace "+inline(caption)+"}")
    while k<len(lines):
        line=lines[k]
        if not line.strip():
            k+=1
            continue
        if line.startswith("### "):
            put_image()
            num,title=line[4:].split("　",1)
            sec+=1
            require(int(num)==sec and "$" not in title and "`" not in title,line)
            if (n,sec) in {(2,3),(14,2),(20,2),(28,5),(34,5),(35,2)}:
                buf.append(r"\newpage")
            buf.append(r"\sect{h"+c.num+"-"+num+"}{"+num+"}{"+one(title)+"}")
        elif line=="$$":
            end=lines.index("$$",k+1)
            formula="\n".join(lines[k+1:end])
            require("$" not in formula and "`" not in formula,formula)
            buf.append(r"\["+"\n"+formula+"\n"+r"\]")
            k=end
        elif line.startswith("~~~"):
            end=lines.index("~~~",k+1)
            buf.append(snippet(lines[k+1:end]))
            k=end
        elif line.startswith("|"):
            end=k
            while end<len(lines) and lines[end].startswith("|"):end+=1
            buf.append(table(lines[k:end],n))
            k=end-1
        elif re.match(r'^(\* |- |\d+\. )',line):
            ordered=line[0].isdigit()
            pat=r'^\d+\. ' if ordered else r'^[*-] '
            name="enumerate" if ordered else "itemize"
            buf.append(r"\begin{"+name+"}")
            while k<len(lines) and re.match(pat,lines[k]):
                buf.append(r"\item "+inline(re.sub(pat,'',lines[k])))
                k+=1
            buf.append(r"\end{"+name+"}")
            k-=1
        else:
            row=[line]
            while k+1<len(lines) and lines[k+1] and not lines[k+1].startswith(('$$','#','|','~~~')):
                k+=1
                row.append(lines[k])
            txt="".join(row)
            if (n,txt.split("**")[1] if txt.startswith("**") else "") in {
                    (17,"这两种阶不能并存。"),(23,"在完整陪集上取平均。"),(24,"中心的范围。")}:
                buf.append(r"\newpage")
            require("](" not in txt and "<a id" not in txt and "~~~" not in txt,txt[:80])
            buf.append(inline(txt)+r"\par")
        k+=1
    put_image()
    buf.append(r"\reading{%"+"\n"+"\n".join(r"\srcref{"+one(d)+"}{"+one(m)+"}" for d,m in c.refs)+"\n}")
    return "\n".join(buf)


def prepare(work):
    book=source()
    images=[]
    text=[]
    for i,c in enumerate(book):
        text.append(chapter(c,i==0 or c.part!=book[i-1].part,images))
    require(len(images)==len(PLATES),"unused image")
    print(f"{len(book)} chapters, {sum(len(c.refs) for c in book)} declaration references, {len(images)} figures")
    plates.draw(work)
    (work/"contents.tex").write_text(contents(book),encoding="utf-8")
    (work/"chapters.tex").write_text('\n'.join(text),encoding="utf-8")
    shutil.copyfile(HERE/"style.tex",work/"detail.tex")
    return book

def typeset(work,times=2):
    env=dict(os.environ,SOURCE_DATE_EPOCH="1798466400",FORCE_SOURCE_DATE="1",TZ="UTC")
    for i in range(times):
        p=subprocess.run(["xelatex","-no-shell-escape","-halt-on-error",
                          "-interaction=nonstopmode","detail.tex"],cwd=work,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (work/f"detail-pass{i+1}.txt").write_bytes(p.stdout)
        if p.returncode:
            raise RuntimeError(p.stdout.decode(errors="replace")[-1300:])
    log=(work/"detail.log").read_text(errors="replace")
    return re.findall(r"(?mi)^.*(?:Overfull|Missing character|undefined references|destination.+not found|multiply defined|duplicate destination|Token not allowed).*$",log)


def check_navigation(dest):
    """Verify chapter boundaries in both tables used by the reader."""
    import sys
    sys.path.insert(0,str(REVIEW))
    try:
        import check_refs
        spans=check_refs.check()
    finally:
        sys.path.pop(0)
    for number,(p,q) in spans.items():
        require(p==dest["c"+number]+1,("chapter location",number))
        require(q==(84 if number=="36" else dest["c"+f"{int(number)+1:02d}"]),("chapter end",number))
    ranges=[]
    short_pages=set()
    guide="../review/正七边形全等五分不可行的形式化证明.pdf"
    def interval(cell,target):
        match=re.fullmatch(r"\[(\d+)(?: 至 (\d+))?\]\(([^)]+)#page=(\d+)\)",cell)
        require(match and match[3]==target and match[1]==match[4],cell)
        a,b=int(match[1]),int(match[2] or match[1])
        require(a<=b,cell)
        return a,b
    for row in (HERE/"README.md").read_text(encoding="utf-8").splitlines():
        if not row.startswith("|") or "#page=" not in row:continue
        cells=row.split("|")
        a,b=interval(cells[2],guide)
        short_pages.update(range(a,b+1))
        p,q=interval(cells[3],NAME+".pdf")
        m=re.fullmatch(r"\[(\d\d)(?: 至 (\d\d))?　.+\]\(\.\./\.\./证明详解\.md#s(\d\d)\)",cells[4])
        require(m and m[1]==m[3],cells[4])
        start,end=m[1],m[2] or m[1]
        require(p==spans[start][0] and q==spans[end][1],("guide",cells[3]))
        ranges.append(list(range(int(start),int(end)+1)))
    require(len(ranges)==17 and sum(ranges,[])==list(range(1,37)),"guide chapters")
    require(short_pages==set(range(3,21)),"guide pages")
    print("17 reading routes and 306 declaration locations checked")


def check(pdf,book):
    def norm(text):
        return re.sub(r"\s+", "", text)
    raw = textmaps.verify(pdf)
    pages = [norm(t) for t in raw]
    reader = PdfReader(str(pdf),strict=True)
    require(len(pages)==len(reader.pages)==84 and reader.metadata.title==NAME,"metadata or pages")
    dest = {k:reader.get_destination_page_number(v) for k,v in reader.named_destinations.items()}
    check_navigation(dest)
    expected=[("cover","扉页"),("toc1","目录 · 从几何到共心"),("toc2","目录 · 从共心到结论")]
    require([dest[name] for name,_ in expected]==[0,1,2],"front matter")
    targets=[["toc1","c34","c36"]]+[["c"+c.num for c in book if c.contents==k] for k in (1,2)]
    targets[1]+=["toc1","toc2"]
    targets[2]+=["c01","c02","c06","c08","c32","c33","c36","c35","c34","toc1","toc2"]
    for i,c in enumerate(book):
        start=dest["c"+c.num]
        end=dest["c"+book[i+1].num] if i<len(book)-1 else len(pages)
        require(len(targets)==start and start<end,c.num)
        if i==0 or c.part!=book[i-1].part:
            require(dest["part"+c.num]==start,c.part)
            expected.append(("part"+c.num,c.part))
        expected.append(("c"+c.num,c.num+"　"+c.title))
        for h in re.findall(r"(?m)^### (.*)$",c.text):
            key="h"+c.num+"-"+h.split("　")[0]
            require(start<=dest[key]<end and norm(h) in pages[dest[key]],(key,h))
            expected.append((key,h))
        title=c.num+norm(c.title)
        require(title in pages[start] and title in pages[c.contents],c.title)
        require(title+str(start+1) in pages[c.contents].replace(".",""),("wrong page number",c.num))
        for decl,mod in c.refs:
            require(decl+mod+".lean" in pages[end-1],(c.num,decl,mod))
        for k in range(start,end):
            links=["toc"+str(c.contents)]
            if i:links.append("c"+book[i-1].num)
            if i+1<len(book):links.append("c"+book[i+1].num)
            targets.append(links)
            require(pages[k].endswith(f"{k+1}/{len(pages)}"),("page label",k+1))
    def flatten(items):
        for item in items:
            if isinstance(item,list):yield from flatten(item)
            else:yield item.title,reader.get_destination_page_number(item)
    require(list(flatten(reader.outline))==[(title,dest[key]) for key,title in expected],"outline")
    total=0
    for i,p in enumerate(reader.pages):
        require(abs(float(p.mediabox.width)-595.28)<.2 and
                abs(float(p.mediabox.height)-841.89)<.2,("paper",i+1))
        actual=[]
        for ref in p["/Annots"]:
            a=ref.get_object()
            require(a["/Subtype"]=="/Link" and a["/A"]["/S"]=="/GoTo",("action",i+1))
            name=str(a["/A"]["/D"])
            require(dest[name] in range(len(pages)),("link",name))
            x,y,x1,y1=map(float,a["/Rect"])
            require(0<=x<x1<=596 and 0<=y<y1<=842,("link bounds",i+1,name))
            actual.append(name)
        require(actual==targets[i],("links",i+1,actual,targets[i]))
        total+=len(actual)
    sample="".join(pages[dest["c34"]:dest["c35"]])
    for n in re.findall(r"\d{8,}",book[33].text):
        require(n in sample,("lost digits",n))
    for n in ("1,639,534","217,609","1,421,925","theoremnot_five:¬Five7"):
        require(n in "".join(pages[dest["c35"]:dest["c36"]]),n)
    print(f"{len(pages)} A4 pages, {len(expected)} outline entries, {total} internal links")
    print(file_hash(pdf),pdf)


def build(work,output):
    book=prepare(work)
    bad=typeset(work)
    require(not bad,bad)
    doc=work/"detail.pdf"
    textmaps.attach(doc)
    check(doc,book)
    output.parent.mkdir(parents=True,exist_ok=True)
    if doc!=output:
        shutil.copyfile(doc,output)
    print("Saved",output)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,default=HERE/(NAME+".pdf"))
    parser.add_argument("--work",type=Path,help="use an empty directory and keep intermediates")
    parser.add_argument("--check",type=Path,metavar="PDF",help="check an existing copy")
    args=parser.parse_args()
    if args.check:
        check(args.check,source())
    elif args.work:
        args.work.mkdir(parents=True,exist_ok=True)
        require(not any(args.work.iterdir()),"work directory must be empty")
        build(args.work.resolve(),args.output.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            build(Path(tmp),args.output.resolve())


if __name__=="__main__":
    main()

