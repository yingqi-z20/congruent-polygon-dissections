"""Build the Chinese study draft with the project's macOS book fonts, ReportLab, Pandoc and XeLaTeX."""
from pathlib import Path
from math import tau, sin, cos
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WORK = ROOT / 'tmp/pdfs/seventeen'
OUT = ROOT / 'output/pdf/正十七边形的全等五分-初稿.pdf'
sys.path.insert(0, str(HERE.parent / 'book'))
from figures import Sheet, A4, dark, teal, clay, muted, line, soft, grey
from build import texbody

CHAPTERS = [
    ('原题与反证思路', '主稿', '先找出一对镜像伙伴，再按其余三份的相对转角分类。', HERE.parent/'十七边形.md'),
    ('从角度轨道到顶点投影', '几何归约', '保向型和混合型共用一套坐标。两种情形的占用方程有一项不同。', HERE/'README.md'),
    ('混合型最后几类角域的排除', '新增引理', '第 7 轮留下的 3,272 条记录中，仅 6 条还需在更细网格上检验。', HERE/'缩减.md'),
    ('计算记录与独立复核', '复核说明', '本章区分已经运行的分项、可以重放的计算，以及有待独立核实的数学问题。', ROOT/'复核记录/十七边形/README.md'),
]


def R(t):
    return complex(cos(tau*t/17), -sin(tau*t/17))


def cover():
    w,h = A4
    s=Sheet(WORK,'front',w,h)
    s.p.setTitle('正十七边形的全等五分')
    s.text(53+66j,'正多边形的全等分割',12,'Bold',teal)
    s.text(w-53+66j,'五等分专题     /     17',11.5,'Bold',muted,'r')
    s.stroke(53+82j,w-53+82j,line,.8)
    s.text(52+155j,'正十七边形的全等五分',34,'Bold')
    s.text(54+192j,'计算机辅助反证初稿',16,'CN',teal)
    s.text(w-54+192j,'待独立复核',12,'CN',clay,'r')
    z=w/2+408j
    pts=[z+146*R(i) for i in range(17)]
    s.area(pts,'#F6FAF9',line,1.5)
    s.area([z]+pts[1:9],soft)
    s.area([z]+pts[9:17],'#FCF1E9')
    s.stroke(z-208,z+208,muted,.7,[3,3])
    for j in (1,8):
        s.stroke(z,pts[j],line,.8)
    for j in range(17):
        if j not in (0,8,16):
            s.stroke(pts[j],pts[j+1],teal if j<=7 else clay,1.8)
        s.dot(pts[j],4.1,dark if not j else teal if j<=8 else clay,'#ffffff',1)
    s.dot(z,2.2,dark)
    s.text(z-6+17j,'O',12,'It')
    s.text(z+201-9j,'S',14,'It',muted)
    s.text(z-12-82j,'X',19,'It',teal,'c')
    s.text(z-12+91j,'SX',19,'It',clay,'c')
    s.text(w/2+595j,'八对镜像顶点与轴上顶点',12,'Bold',dark,'c')
    s.text(w/2+617j,'图示一种待检验的顶点接触方式，颜色只区分两组顶点。',10.5,'CN',muted,'c')
    s.stroke(53+659j,w-53+659j,line,.8)
    for x,num,cap in [(117,'3,272','第 7 轮未决记录'),(296,'6','需再细分的记录'),(475,'0','末段检验未决记录')]:
        s.text(x+709j,num,28,'Num',teal,'c')
        s.text(x+737j,cap,11,'CN',dark,'c')
    s.stroke(53+768j,w-53+768j,line,.8)
    s.text(53+796j,'有限多边形并   /   允许反射、不连通及孔洞',10.5,'CN',muted)
    s.text(w-53+796j,'2026 年 12 月',10.5,'CN',muted,'r')
    s.end()


def diagram():
    s=Sheet(WORK,'angles',470,184)
    s.p.setTitle('同一接触集的两个坐标系')
    for k,z in enumerate([112+91j,355+91j]):
        pts=[z+65*R(i-4.5*k) for i in range(17)]
        s.area(pts,'#F5FAF9',line,1.1)
        s.stroke(z-83,z+82,muted,.7,[3,3])
        s.stroke(z,pts[1],line,.7)
        s.stroke(z,pts[8],line,.7)
        s.stroke(pts[1],pts[8],clay,1.1)
        for j,p in enumerate(pts):
            if 1<=j<8:
                s.stroke(p,pts[j+1],teal,1.6)
            s.dot(p,2.7 if 1<=j<=8 else 1.7,teal if 1<=j<=8 else muted)
        s.dot(z,1.6)
        if not k:
            s.dot(z+13,2.5,clay)
            s.text(z+10+14j,'c',11,'It',clay)
            s.text(24+72j,'16',10.5,'Num',teal)
            s.text(184+67j,'2',10.5,'Num',teal)
            s.text(187+104j,'0',10.5,'Num',muted)
            s.text(112+181j,'母图顶点的双倍下标  i',11,'CN',dark,'c')
        else:
            s.text(375+21j,'+7',10.5,'Num',teal)
            s.text(375+165j,'-7',10.5,'Num',teal)
            s.text(355+181j,'转动后的相对下标  g',11,'CN',dark,'c')
    s.stroke(212+91j,246+91j,muted,1)
    s.stroke(241+87j,246+91j,muted,1)
    s.stroke(241+95j,246+91j,muted,1)
    s.text(229+82j,'-9/2',11,'Num',muted,'c')
    s.end()


def detail():
    # The zero of 7*alpha-beta in a small subinterval of x.
    s=Sheet(WORK,'ratio',464,90)
    s.p.setTitle('偏差比值的一个等号分点')
    s.stroke(24+45j,440+45j,muted,.9)
    for i,lab in enumerate(['1/16','1/8','3/16']):
        x = 24+208*i
        s.stroke(x+40j,x+50j,muted,.9)
        s.text(x+68j,lab,11,'Num',dark,'c')
    s.stroke(24+45j,230+45j,teal,2)
    s.stroke(234+45j,440+45j,clay,2)
    s.dot(232+45j,4.5,dark,'#FFFFFF',1)
    for x,t,c in [(120,'8x - 1 < 0',teal),(232,'8x - 1 = 0',dark),(344,'8x - 1 > 0',clay)]:
        s.text(x+25j,t,12,'Num',c,'c')
    s.text(454+49j,'x',12,'It',muted,'c')
    s.end()
    # Only distances and threshold crossings are illustrated, not a feasible orbit.
    s=Sheet(WORK,'shift',464,115)
    s.p.setTitle('沿误差坐标向禁区平移')
    def X(u):
        return 26+(u-.18)*5550
    a,b=X(.2),X(.25)
    s.area([a+19j,b+19j,b+77j,a+77j],'#FBEEE7')
    s.stroke(12+65j,446+65j,muted,.85)
    s.text(456+69j,'u',12,'It',dark,'c')
    for x,t in [(a,'1/5'),(b,'1/4')]:
        s.stroke(x+19j,x+78j,clay,.9)
        s.text(x+95j,t,11,'Num',clay,'c')
    s.text((a+b)/2+44j,'标号 8 的负列禁止出现',12,'Bold',clay,'c')
    for i in range(5):
        x=X(.1915+i*.0025)
        s.dot(x+65j,3.5,teal if i<4 else clay,'#FFFFFF',.8)
    s.stroke(44+45j,121+45j,teal,1.1)
    s.stroke(116+41j,121+45j,teal,1.1)
    s.stroke(116+49j,121+45j,teal,1.1)
    s.text(82+32j,'逐步右移',11,'Bold',teal,'c')
    s.end()


def chapter(n,path):
    raw=path.read_text().split('\n',1)[1]
    raw=re.sub(r'^\[.*? · \[.*?$', '',raw,flags=re.M).strip()
    if n==1:
        raw=raw[raw.index('## 一'):]
    if n==2:
        raw=raw[raw.index('## 分类'):]
        raw=raw.split('按[复核记录]')[0]
    if n==4:
        raw=raw[raw.index('[合并检验日志]'):]
        raw=raw.replace('python3 -B five/seventeen/check_reduction.py 复核记录/十七边形/mixed/stage7.txt --jobs 8',
            'python3 -B five/seventeen/check_reduction.py '+chr(92)+'\n    复核记录/十七边形/mixed/stage7.txt --jobs 8')
    def link(m):
        label,src=m.groups()
        if not (path.parent/src.split('#')[0]).exists():
            raise ValueError((path,src))
        if re.fullmatch(r'[a-zA-Z0-9_./+-]+',label) and '.' in label:
            return chr(96)+label+chr(96)
        return label
    raw=re.sub(r'\[([^\]\n]+)\]\(([^ )\n]+)\)',link,raw)
    raw=re.sub(r'(?ms)^```math\n(.*?)^```$',r'\\[\n\1\\]',raw)
    raw=raw.replace('本轮检验说明','几何归约')
    s=texbody(str(n),raw)
    if n==1:
        s=s.replace(r'\textbf{等差角。}',r'\clearpage\textbf{等差角。}',1)
    if n==2:
        pos=s.index('记 '+r'\(\pi_s')
        s=s[:pos]+r'''\Hfig{angles}{.90}{图 1\quad 取 \(J=0,\ d=7,\ I=\{2,4,\ldots,16\}\)。中点下标为 9，顺时针转 \(9/2\) 步后，弦的两端正好对应 \(g=\pm7\)。绿色点只表示接触。}
''' + s[pos:]
    if n==3:
        p=s.index(r'\subsection*{6.')
        s=s[:p]+r'''\Hfig{ratio}{.94}{图 2\quad 若 \(a=3+\alpha,\ b=4+\beta,\ \alpha,\beta>0\)，则 \((7a-b-17)/D_0=8x-1\)。图中只标出这一项的变号点，\(x=1/8\) 须单独处理。}
''' +s[p:]
        s=s.replace(r'\subsection*{7.',r'\clearpage\subsection*{7.')
        p=s.index('若这些列中的某个')
        s=s[:p]+r'''\Hfig{shift}{.92}{图 3\quad 取 \(|\delta|=1/400\) 示意标号 8 的负列向正侧前进。即使步长更小，首次到达 \(1/5\) 时也不会超过 \(1/4\)。标号 9 的正列向负侧移动。}
''' +s[p:]
    if n==4:
        s=s.replace(r'\subsection*{对照网格',r'\clearpage\subsection*{对照网格')
    # Match the four level-0 chapter bookmarks; keep all local names intact.
    return s.replace(r'\subsection*{', r'\subsection{').replace(r'\subsubsection*{', r'\subsubsection{')


def main():
    WORK.mkdir(parents=True,exist_ok=True)
    cover()
    diagram()
    detail()
    layout=(HERE.parent/'book/layout.tex').read_text().replace('正十一边形','正十七边形')
    layout=layout.replace('研究稿','待独立复核').replace('计算机辅助证明','计算机辅助反证初稿')
    layout=layout.replace('正十七边形不能分成五份全等的有限多边形并','正十七边形的全等五分')
    layout=layout.replace('证明索引','阅读索引').replace('1.178','1.147').replace('初稿稿','初稿')
    layout=layout.replace('level=1,dest=H#1','level=0,dest=H#1').replace(r'\setcounter{secnumdepth}{0}',r'\setcounter{secnumdepth}{-1}')
    out=[layout,r'''
\makeatletter
\renewcommand*{\toclevel@subsection}{1}
\renewcommand*{\toclevel@subsubsection}{2}
\makeatother
\begin{document}
\thispagestyle{empty}\hypertarget{title}{}\bookmark[level=0,dest=title]{正十七边形的全等五分}
\noindent\makebox[\textwidth][c]{\smash{\raisebox{-\dimexpr\paperheight-24mm-\topskip\relax}{\includegraphics[width=\paperwidth]{front.pdf}}}}\null
\clearpage\hypertarget{outline}{}\bookmark[level=0,dest=outline]{阅读索引}
{\color{ink}\sffamily\bfseries\fontsize{21pt}{27pt}\selectfont 结论与阅读索引\par}
\par\vspace{3mm}
{\color{bluegreen}\sffamily\large 初步结论\quad 在有限多边形并模型下，正十七边形不能全等五分。\par}
该结论同时依赖数学归约和有限检验。分支计算已经完成，几何推导和实现仍待独立复核。项目题表暂保留“未解有记录”。
\par\vspace{3mm}
\Hgn{四章正文}
{\small\sffamily\color{grey}点击章名或页码跳转。页脚的题名返回本页。\par}
\medskip
''']
    for n,(title,kind,_,_) in enumerate(CHAPTERS,1):
        out.append(r'\Hentry{0'+str(n)+'}{'+title+'}{'+kind+'}')
    out.append(r'''
\par\vspace{4mm}
\Hgn{建议先核对的三个问题}
\textbf{分类是否覆盖所有放置？}\quad 第一章列出定理 30 的四类情形。特别注意，保向型仍然有一对镜像伙伴。只在等差角分支使用了群阶上界。

\textbf{哪些信息可以从一个顶点传到另一个顶点？}\quad 第二章区分接触与完整内角。第三章第二、三、六节分别讨论端点投影、公共反射条件和同一端的两次投影。

\textbf{计算是否遗漏恰好满足等式的角度？}\quad 第三章第五节分别检验开区间和分数点。第七节处理任意小的非零偏移。第四章给出复算范围。
\par\vspace{3mm}
\Hgn{原文与共同引理}
{\small 本册合编十七边形的四份文稿，保留项目中的定理编号。共同引理的证明和原始日志单独存放。以下路径均相对于项目根目录。同一行省略的目录沿用前一项。\par}
\begin{tabular}{@{}ll@{}}
\toprule
\textbf{查阅内容}&\textbf{文档或目录}\\ \midrule
主要论证与技术稿& \texttt{five/十七边形.md}，\texttt{five/seventeen/}\\
定向与四类放置& \texttt{oddsmall/orientation.zh.md}，\texttt{prime.zh.md}\\
例外与空隙界& \texttt{oddsmall/reflection.zh.md}，\texttt{direct11.zh.md}\\
短弧与直线计数& \texttt{oddsmall/shortarc.zh.md}，\texttt{chord.zh.md}\\
旋转伙伴与三阶、六阶& \texttt{five/旋转伙伴.md}，\texttt{five/h3/}，\texttt{five/offset/}\\
几何论证的来源& \texttt{five/thirteen/混合型.md}，\texttt{整数步.md}\\
分支日志与复算入口& \texttt{复核记录/十七边形/}，\texttt{five/replay17.py}\\
\bottomrule
\end{tabular}
''')
    for n,(title,kind,note,path) in enumerate(CHAPTERS,1):
        out.append(r'\Hchapter{0'+str(n)+'}{'+title+'}{'+title+'}{'+kind+'}{'+note+'}')
        out.append(chapter(n,path))
    out.append(r'\end{document}')
    (WORK/'proof.tex').write_text('\n\n'.join(out))
    for _ in range(2):
        p=subprocess.run(['xelatex','-no-shell-escape','-file-line-error','-halt-on-error',
                          '-interaction=nonstopmode','proof.tex'],cwd=WORK,text=True,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
        if p.returncode:
            print(p.stdout[-1500:])
            raise SystemExit(p.returncode)
    for l in p.stdout.splitlines():
        if re.search('Overfull|Missing character|Warning|Output written',l):
            print(l)
    OUT.parent.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(WORK/'proof.pdf', OUT)
    print(OUT)


if __name__ == '__main__':
    main()
