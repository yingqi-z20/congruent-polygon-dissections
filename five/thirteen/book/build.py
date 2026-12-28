"""Theorem 41 in Chinese. Run from the project root with Python 3.12."""
import argparse
import calendar
from math import gcd
import os
from pathlib import Path
import re
import shutil
import subprocess
from diagrams import draw
import build as base  # diagrams puts the shared book directory first on sys.path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
WORK=ROOT/'tmp'/'pdfs'/'tridecagon'
OUTPUT=ROOT/'output'/'pdf'/'正十三边形的全等五分.pdf'


def common(index):
    part,items=base.CHAPTERS[index]
    out=[]
    for k,title,kind,desc in items:
        desc=desc.replace('十一边形','十三边形').replace('33 的倍数','39 的倍数')
        if k=='main':
            kind='定理 41'
            desc=desc.replace('第 14 至 17 章','第 12 至 15 章')
        if k=='span':
            desc='第 10 章给出适用于素数边数至少为 11 的代入。此处保留原有的七边形记号和式号，便于核对移用范围。'
        if k=='corners':
            desc='保留非对称部分的模式、临界阶的等角接触论证及三状态检验。十三边形的临界阶为 39。'
        if k=='chord':
            title='直线上的占用跨度'
            desc='第 13 章沿空隙剪开后，使用本章的整数下标跨度下界。'
        out.append((k,title,kind,desc))
    return part,out


CHAPTERS=[common(0),common(1),
('第三编　共同中心上的三种放置',[
    ('direct11','张成条件与保向非等差角的空隙','定理 33、34','定理 33 适用于所有素数边数至少为 11 的母图。定理 34 给出十一边形算例，下一章在十三边形上重新推导和检验。'),
    ('direct13','保向非等差角的排除','定理 36','利用相邻空隙、接触顶点和弦方向，列出五组有理域并逐组排除。'),
    ('prime_ap','等差角与有方向的顶点接触','等差角命题','保向和混合型共有 70 种等差角参数。每种覆盖 16 个闭角带。两个特别角带还要区分趋向顶点的方向。'),
    ('mixed13','混合非等差角与顶点集合','混合型命题','把两种中心符号放到共同坐标中。对 30 个分组、188 个可能的顶点集合建立必要条件。')]),
('第四编　混合型的排除和全题复核',[
    ('cycles','整数步附近的有向环','离散引理','从完整内角和轨道覆盖方程出发，逼出整数步附近的周期和偏差限制。'),
    ('compute','连续参数和位移多面体','有限检验','把第 13、14 章的几何条件落实到有限检验，给出向外取整、分支和预算耗尽时的处理。'),
    ('audit13','共同归约与有限检验的复核','核验范围','列明代入的前提和独立核对的对象，区分数学推导与可由程序重现的结论。'),
    ('report','结论与复算记录','重放方法','从分支总表到核验程序，给出运行环境、输入、复算命令和逐项记录。')]),
common(4),common(5)]
ITEMS=[x for _,group in CHAPTERS for x in group]
NUM=base.NUM={key:f'{i:02}' for i,(key,*_) in enumerate(ITEMS,1)}
base.FILES.update({'main':'five/十三边形.md','newap':'five/thirteen/等差角.md',
    'mixed13':'five/thirteen/混合型.md','cycles':'five/thirteen/整数步.md',
    'compute':'five/thirteen/计算说明.md','audit13':'five/thirteen/复核说明.md',
    'report':'复核记录/十三边形/README.md'})
piece,file,convert,texbody=base.piece,base.file,base.convert,base.texbody
base.DEST={file(key):key for key in NUM}
base.DEST.update({file('orientation'):'orientation',file('m42'):'six',file('more'):'six',
                  file('large'):'center',file('ap'):'corners',file('newap'):'prime_ap'})


def contents(key):
    if key=='main':return [piece(key,last='## 复核入口')]
    if key=='h3':return [piece(key,last='默认深度上限为九。')]
    if key=='prime_ap':
        # Adapt the parameter-independent argument and derive the steps afresh.
        p,a=piece(key,'两种都可写为','## 五、')
        a=r'''**命题。** 在定理 30 的第四种放置中，正十三边形不能有保向等差或混合等差的三元组。反设有这样的五等分。'''+a
        a=a.replace('$p=11$','$p=13$').replace(r'\pi/11',r'\pi/13').replace('$22$','$26$').replace('p_5,p_6','p_6,p_7')
        rows=[]
        for h in range(9,39,3):
            steps=','.join(str(s) for s in range(1,(h+1)//2) if gcd(s,h)==1)
            rows.append(f"| {h} | {'0' if h%6 else '0,1'} | {steps} |")
        a=a[:a.index('| 9 |')]+'\n'.join(rows)+'\n\n'+a[a.index('## 二、'):]
        a=a.replace('由 $3\\mid h$、',r'由定理 33，$9\le h<39$。由 $3\mid h$、')
        a=a.replace('与 [定理 26 第六节](chord.zh.md) 相同，','对这里的尺度，')
        a=a.replace('排除当前盒时始终须有','在没有使用下一节补充判据时，排除当前盒须有')
        return [(p,a),piece('newap','## 有方向')]
    if key=='chord':return [piece(key,'## 一、','## 二、')]
    return base.contents(key)


def adjust(k,s):
    if k in ('main','h3','chord'):
        pass
    else:
        s=base.adjust(k,s)
    if k=='rank':
        s=s.replace('至少九个独立','至少十一个独立').replace('$d=9b$','$d=11b$').replace(r'$r_*\ge8b$',r'$r_*\ge10b$')
    if k=='h3':
        s+=r'''

本章只列正十三边形。观测路径的深度上限为九，参数盒的二分深度另计。16 个初始区间共得到 2,252,087 个叶盒。重算命令如下，分割树的第二套核验见第 16 章第五节。

~~~sh
c++ -std=c++17 -O3 -ffp-contract=off five/h3/verify.cpp -o /tmp/search3
/tmp/search3 13 16
~~~'''
    if k=='prime':
        s=s.replace('定理 40 无需','定理 41 无需')
    if k=='direct13':
        s=s.replace('python3 -B verify_direct13.py','python3 -B oddsmall/verify_direct13.py')
    if k=='prime_ap':
        s=s.replace('## 有方向的顶点接触',r'''## 五、有方向的顶点接触

在 $(h,s,\beta)=(9,1,0)$ 的第 3 带和 $(12,1,1)$ 的第 14 带，还需以下判据。角带从零编号。写 $P_k=P_k^+, M_k=P_k^-$。由 $q>26$ 得 $u^{26h}\ne1$。''')
        s=s.replace('对 $j=0,\\ldots,6$ 的两个方向',r'''\Hfig{directions}{.93}{图 1　外法向弧重叠时，两处支撑必须在同一点。右图画出两内角相交后仍能沿边趋近的两个方向。}

对 $j=0,\ldots,6$ 的两个方向''')
        s=s.replace('## 整数实现和复算','## 六、整数实现和复算')
    if k=='mixed13':
        s=s.replace('### 前置结论的适用范围',r'''\Hfig{orbit}{.89}{图 2　每个取一的列占用三行。每个角位的两行须同为空或同为满。图中只表示邻接关系。}

### 前置结论的适用范围''')
        s=s.replace('## 3. 两种坐标和接触约束',r'''\Hfig{groups}{.94}{图 3　顶点接触的两个候选集合，标号为步数的两倍。青色为 $X$，橙色为 $SX$，深色顶点由 $Y$ 完整覆盖。右图两份在标号 13 的顶点相遇。}

## 3. 两种坐标和接触约束''')
    if k=='compute':
        m=re.search(r'(?m)^\| 轮次 .*?(?=\n\n)',s,flags=re.S)
        lines=m[0].splitlines()
        assert len(lines)==10
        values=[' & '.join(x.strip() for x in line.strip('|').split('|'))+r' \\' for line in lines[2:]]
        s=s[:m.start()]+r'''\par\noindent\begin{minipage}{\linewidth}\small\centering
\begin{tabular}{@{}rcrrrrr@{}}\toprule
轮次 & 角宽上限 & 局部半径 & 空隙半径 & 输入记录 & 未决记录 & 未决 $t$ 区间\\\midrule
'''+ '\n'.join(values)+r'''
\bottomrule\end{tabular}\par\end{minipage}\par'''+s[m.end():]
    if k=='report':
        s=r'''**结论。** 第 5 章排除旋转伙伴。反射伙伴的四类中，前三类由第 6、8、9 章排除。第四类中的保向非等差角和两种等差角分别由第 10 至 12 章排除。第 13 至 15 章覆盖余下的混合非等差角，八轮检验后未决记录为零。由此得到定理 41。

'''+s
    if k=='blocks':
        s=s.replace('十一边形的直接验算见第 30 章第一节','十三边形的直接验算见第 16 章第四节')
    if k=='center':
        s=s.replace('十一边形','十三边形').replace(r'8\varphi(m/11)',r'10\varphi(m/13)').replace('q=m/h>22','q=m/h>26')
    if k=='offset':
        s=s.replace('对十一边形，零位移','对十三边形，零位移')
    if k=='shortarc':
        s=s.replace('第 12 章','第 13 章').replace('第 10、11 章','第 10、12 章').replace('D/h<2/33','D/h<2/39')
    if k=='chord':
        s=r'''取第 26 章的混合型，两个有向步长记为 $a,-b$，其中 $a,b>0$，$a\ne b$，$a,b$ 模六相等且为单位。本章采用模 $h$ 的整数下标，第 13 章用 $13/h$ 乘这些整数得到角步数。

'''+s.replace('乘数非零，因为定理 22 排除 $a=b$。',r'乘数非零，因为本章假定 $a\ne b$。')
    return s


def render(work,passes):
    if passes < 1:raise ValueError('passes')
    work.mkdir(exist_ok=True,parents=True)
    draw(work)
    out=[(base.HERE/'layout.tex').read_text().replace('正十一边形','正十三边形'),r'''
\begin{document}
\pagenumbering{roman}
\thispagestyle{empty}\hypertarget{title}{}\bookmark[level=0,dest=title]{正十三边形的全等五分}
\noindent\makebox[\textwidth][c]{\smash{\raisebox{-\dimexpr\paperheight-24mm-\topskip\relax}{\includegraphics[width=\paperwidth]{front.pdf}}}}\null
\clearpage\hypertarget{outline}{}\bookmark[level=0,dest=outline]{证明索引}
{\color{ink}\sffamily\bfseries\fontsize{21pt}{27pt}\selectfont 证明索引\par}
\vspace{1.1mm}
{\color{grey}\sffamily\small 点击章名或页码跳转。页脚标题返回本页。另见\hyperlink{outline-app}{附录索引}。\par}
\begingroup\linespread{1.10}\selectfont\setlength{\parskip}{4pt}''']
    for title,items in CHAPTERS:
        if title.startswith('附录一'):
            out.append(r'''\endgroup
\vspace{6mm}\Hgn{阅读提示}
{\small\noindent 只看新增的两处论证，可从\hyperlink{H12}{第 12 章图 1}和\hyperlink{H13}{第 13 章图 3}开始。前者区分沿哪条边趋近顶点，后者说明为什么原负中心情形要保留两个镜像份接触同一顶点的可能。\par
要检查计算，先读\hyperlink{H16}{第 16 章}的核验范围，再按\hyperlink{H17}{第 17 章}选用存档检查、短例或从头重算。全稿尚待独立审阅。\par}
\clearpage\hypertarget{outline-app}{}\bookmark[level=0,dest=outline-app]{附录索引}
{\color{ink}\sffamily\bfseries\fontsize{21pt}{27pt}\selectfont 附录索引\par}
\vspace{1.1mm}
{\color{grey}\sffamily\small 下列十章补充证明中使用的共同引理，核验范围见第 16 章。\par}
\begingroup\linespread{1.10}\selectfont\setlength{\parskip}{4pt}''')
        out.append(r'\Hgn{'+title+'}')
        for key,title,kind,desc in items:
            out.append(r'\Hentry{'+NUM[key]+'}{'+title+'}{'+kind+'}')
    out.append(r'''\endgroup
\vspace{4mm}
\Hnote{各篇的定理与式号沿用原编号。第 1、16 章说明共同引理在十三边形中的用法，第 17 章给出复算命令和记录。}
\vspace{5mm}\Hgn{符号换用}
{\small 共同归约中，$m$ 是实际旋转子群的阶，$h$ 是三份之间角度比生成的群阶，$q=m/h$。三份的并为 $Y$，另两份为 $X,SX$，$S$ 表示关于母图实轴的反射。\par
\hyperlink{H12}{第 12 章}以 $s/h$ 周表示等差角的步长。图 1 及其方向判据采用每周十三步的单位。\par
从\hyperlink{H13}{第 13 章}起，两个保向角记为 $a,-b$ 步，相应的整数指数是 $A'=ha/13$ 与 $-B'=-hb/13$。顶点用双倍步数编号。第 27 章恢复模 $h$ 的整数下标。\par
在混合型的正中心坐标中，$J$ 是两份镜像都未接触的最远顶点对的双倍角距，$d$ 是一份接触的顶点跨度，以步为单位。混合型的角参数 $t$ 和第 12 章的平移量 $t$ 含义不同。\par}
\clearpage\pagenumbering{arabic}''')
    for title,items in CHAPTERS:
        out.append(r'\Hgroup{'+title+'}{'+NUM[items[0][0]]+'}')
        for k,title,kind,desc in items:
            out.append(r'\Hchapter{'+NUM[k]+'}{'+title+'}{'+title+'}{'+kind+'}{'+desc+'}')
            raw=[]
            for segment in contents(k):
                if isinstance(segment,str):raw.append('## '+segment)
                else:raw.append(convert(*segment))
            body=adjust(k,'\n\n'.join(raw))
            out.append(texbody(k,body))
    out.append(r'\end{document}')
    (work/'proof.tex').write_text('\n\n'.join(out))
    for i in range(passes):
        log=work/f'xelatex{i+1}.txt'
        with log.open('w') as f:
            proc=subprocess.run(['xelatex','-no-shell-escape','-file-line-error','-halt-on-error',
                  '-interaction=nonstopmode','proof.tex'],cwd=work,stdout=f,stderr=subprocess.STDOUT)
        if proc.returncode:
            print(log.read_text()[-1250:])
            raise SystemExit(proc.returncode)
    print(work/'proof.pdf')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,default=WORK)
    p.add_argument('--proof',action='store_true',help='one pass in working directory only')
    args=p.parse_args()
    os.environ['SOURCE_DATE_EPOCH']=str(calendar.timegm((2026,12,29,0,0,0)))
    render(args.work.resolve(),1 if args.proof else 2)
    if not args.proof:
        OUTPUT.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(args.work/'proof.pdf',OUTPUT)
        print(OUTPUT)
