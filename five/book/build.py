"""Build the Chinese research edition. See README.md for dependencies.

Layout follows the project's heptagon volume. Chapters have their original
local numbering. All geometry is drawn as vectors by figures.py.
"""
import argparse
import calendar
import os
from pathlib import Path
import re
import shutil
import subprocess

from figures import draw

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
WORK=ROOT/'tmp'/'pdfs'/'undecagon'/'book'
OUTPUT=ROOT/'output'/'pdf'/'正十一边形的全等五分.pdf'
CHAPTERS=[
('第一编　命题与共同归约',[
    ('main','五份全等的量词与反证路线','定理 40','从对称伙伴出发，说明各分支所需的假设。只关心本次新增部分，可先读第 14 至 17 章。'),
    ('orientation','端点方程与母图对称','定理 1–3','任意有限多边形并的边界都有有限支撑的端点质量。由其可加性得到定向限制、对称伙伴和角度群有限性。'),
    ('rank','位移张成空间和核维数','定理 4、5','在实际生成的旋转子群上考察端点矩阵。十一边形的旋转群阶是 33 的倍数。'),
    ('tri','三阶旋转中心和奇数阶字符','定理 6、7、9 节选','在四份同向的假设下，三份同向角恰好相差三分之一周时需要共同中心。本章也给出分类时用到的奇数阶字符判据。')]),
('第二编　对称伙伴的分类与排除',[
    ('rot','旋转伙伴的八种模式','定理 P','先限制奇异字符和角度，再用齐次代数方程及区间验证。有限加强包括正十一边形。'),
    ('h3','三份绕同一点旋转，另两份互为镜像','三阶分组','给每个盒子寻找一组内外观测。从整数清单逐项验证，最后在整盒上排除。'),
    ('prime','反射伙伴的四种可能','定理 30、31 节选','角度比生成的群阶记为 h。只需区分三阶分组、八种例外、六阶实位移和三份具有共同实中心四类。'),
    ('reflection','六倍素数阶的八种例外','定理 32','其中四型直接矛盾，其余四型必有旋转伙伴，因而由第 5 章排除。'),
    ('offset11','六阶实位移的全部角带','实位移检验','把实位移作为自由参数。两个定向分别核验 64 个闭角带，包括零位移。')]),
('第三编　共同中心与负半轴',[
    ('direct11','保向三元组的角度必须等差','定理 33、34','由张成条件限制局部赋值。对不等差角使用有理多面体，不对角度群阶设截断。'),
    ('prime_ap','保向和混合型的等差角','定理 35','按阶数、步长和定向分成 48 种情形。每种覆盖 16 个角带。'),
    ('chord11','负中心的短弧条件','定理 37','证明中心在母图内部。负中心时，从接触顶点和弦长得到角参数限制，另行核验退化盒。'),
    ('negative11','混合型归约与负中心的排除','引理 38、定理 39','全篇余下两份为反射伙伴。区分 12 种负中心模式，处理整数角和半周附近的缩放极限。')]),
('第四编　正中心与结论',[
    ('mixed','正中心的十种顶点接触分组','必要条件','用轨道空隙、支撑法向和位移多面体排除八组。原日志中的未决记录作为第 16 章的输入。'),
    ('strip','单侧空隙和三连占用','辅助引理','将循环角度沿空隙剪开，利用二值方程在直线上的有限支撑。'),
    ('positive','四顶点和五顶点两组的排除','末两组命题','加强端点投影界。对任意接近的角度作离散递推，并联合使用边内点检查与十二个面的归一化证明。'),
    ('replay','结论与复算记录','核验索引','核对分支衔接、程序范围和跨平台复算结果。精确判定用到的源文件与数据收录在配套材料中。')]),
('附录一　角度和线性代数的共同引理',[
    ('height','只用 Krull 高度定理的秩估计','第 3 章补证','可用此证明代替广义主理想定理。这里给出适用于任意数目右端的矩阵形式。'),
    ('blocks','边界矩、齐次消元和误差估计','定理 R 节选','以七边形的记号说明第 5、8 章借用的消元和整数算术。角度清单和数值结论分别由各章重建。'),
    ('six','六阶混合组的非实位移','定理 14、16、17 节选','本章保留原来的模式记号。只使用路径公式、增广矩和有理函数恒等式，十一边形的计数见第 7 章。'),
    ('center','从核维数推出共同实中心','定理 10、17、18 节选','此处复用非零子式和递推论证。第 7 章已独立给出所需秩下界。'),
    ('offset','六阶差分与凸包','定理 19 节选','第 9 章使用的差分、凸包与局部状态。前两节的几何估计只需凸性、镜像和单位外接圆。')]),
('附录二　共同中心上的轨道引理',[
    ('span','局部赋值的线性张成','定理 20','第 10 章引入十一边形的假设。以下保留原有的七边形记号和式号，便于核对移用范围。'),
    ('corners','出边限制、等差轨道和有限树','定理 21、22 节选','保留非对称部分的模式、临界阶的等角接触论证及三状态检验。十一边形的临界阶为 33。'),
    ('gap','空隙检验与有限状态图','定理 23 节选','第 10 章沿用有理裁切和关于低阶角度关系的有向图，以新的角度界重新计算。'),
    ('shortarc','沿空隙剪开与非对称占用','定理 25 节选','混合型的两个局部引理。第一项保证存在一个角度足够分散的轨道。'),
    ('chord','直线计数、局部列和整数算术','定理 26 节选','第 12 至 16 章借用直线上的跨度下界和弦方向。各章采用的角度单位与误差尺度另行指定。')]),
('附录三　复核与校订',[
    ('algebra_review','角度表和平移秩表的另一种核验','有限域与分圆域','按两种伙伴分别重建角度分类。在两个不同的有限域中逐块检查矩阵秩。'),
    ('review','逐项复核与文稿校订','有效范围与边界','核对各分支的前提，说明顶点集合和投影误差的修订。重点检查边界、直线、单点和搜索预算。'),
    ('numerics','有限检验的重算与适用范围','区间和整数证书','对照不同的算法，说明每项有限检查能验证的结论和仍然使用的前提。')]),
]
ITEMS=[x for _,group in CHAPTERS for x in group]
NUM={key:f'{i:02}' for i,(key,*_) in enumerate(ITEMS,1)}
FILES={'main':'five/十一边形.md','bridge':'five/book/衔接.md','rot':'five/旋转伙伴.md','h3':'five/h3/证明.md',
       'offset11':'five/offset/证明.md','mixed':'five/mixed/证明.md','strip':'five/mixed/单侧空隙.md',
       'triple':'five/mixed/三连.md','positive':'five/positive/证明.md',
       'height':'heptagon5/manuscript/height.md','replay':'复核记录/十一边形/README.md',
       'blocks':'seven/证明.md','six':'oddsmall/m42.zh.md','rank':'oddsmall/orientation.zh.md',
       'tri':'oddsmall/orientation.zh.md',
       'center_intro':'five/book/中心换元.md','algebra_review':'five/review/代数复核.md','review':'five/review/严谨复核.md',
       'numerics':'five/review/计算复核.md'}


def file(key):
    return ROOT/FILES.get(key,'oddsmall/'+key+'.zh.md')


def piece(key,first='',last=''):
    p=file(key)
    raw=p.read_text(encoding='utf-8').split('\n',1)[1]
    # Restore display mathematics and omit repository navigation in the print edition.
    raw=re.sub(r'(?m)^> 研究稿，未经同行评审.*\n','',raw)
    raw=re.sub(r'(?ms)^([ \t]*)```math[ \t]*\n(.*?)^\1```[ \t]*$',r'\1\\[\n\2\1\\]',raw)
    if first:
        raw=raw[raw.index(first):]
    if last:
        raw=raw[:raw.index(last)]
    return p,raw.strip()


def contents(key):
    # A slice always ends at a named heading or a paragraph boundary.
    if key=='orientation':return [piece(key,last='## 九、')]
    if key=='rank':return [piece(key,'## 九、','## 十、')]
    if key=='tri':
        return [piece(key,'## 十、','**定理 8**'),
                piece(key,'## 十二、','接下来证明第二种可能实际上不会出现')]
    if key=='prime':return [piece(key,last='## 六、')]
    if key=='negative11':return [piece('mixed11'),'负中心余下角度',piece(key)]
    if key=='strip':return [piece(key),'短区间上的三连占用定理',piece('triple')]
    if key=='height':return [piece(key,last='## 3.')]
    if key=='blocks':
        return [piece(key,'### 确定反向系数的公共因子','## 六、'),
                piece(key,'### 观测点与误差','## 八、')]
    if key=='six':
        return [piece('large','## 一、','设 $m>2940$ 为偶数'),
                piece('more','### 反射与单位根','## 二、'),
                piece('m42','将五份放置统一记为','这是定理 5 中所有单项式'),
                piece('more','### 右端增广与边界矩','## 三、'),
                piece('m42','## 三、','## 五、'),
                '定理 16 的混合组恒等式',piece('more','## 五、','## 六、'),
                '定理 17 的一致计数',piece('large','## 六、','## 七、')]
    if key=='center':
        return [piece('center_intro',last='**计数之后'),
                piece('large',r'固定 $j\bmod h$','若不存在 $C_j=0$'),
                piece('center_intro','**计数之后','## 递推结论'),
                piece('large',r'取 $\eta=\exp(2\pi i/h)$','## 三、'),
                piece('center_intro','## 递推结论'),
                '定理 18 的有符号矩阵递推',piece(key,'同处也给出下标的同余限制。'),
                '定理 10 中保向情形的两步递推',
                piece('orientation','写三个入选的放置为','定理 5 及其加强的证明适用于这个删列矩阵')]
    if key=='offset':return [piece(key,last='## 四、')]
    if key=='corners':return [piece(key,last='## 四、'),
                              '定理 22 所用的局部检验',piece('ap','## 二、','## 三、')]
    if key=='gap':return [piece(key,'两种情形都给出实际的局部二值赋值')]
    if key=='shortarc':return [piece('smallmix','置 $f=', '只要 $J$ 非空'),
                               piece(key,'## 一、','## 二、'),
                               '二、有向步长的记号',piece(key,'记 $P_k=q^+_k,M_k=q^-_k$','## 四、')]
    if key=='chord':return [piece(key,'## 一、','用支持有符号')]
    return [piece(key)]


DEST={file(key):key for key in NUM}
DEST.update({file('orientation'):'orientation',file('mixed11'):'negative11',file('triple'):'strip',
             file('m42'):'six', file('more'):'six', file('large'):'center',file('ap'):'corners'})


def chapter(target,caption):
    key=DEST.get(target)
    if key=='orientation':
        if re.search('定理 ?10|第十三节',caption):key='center'
        elif re.search('定理 ?[6-9]|第十[一二]?节',caption):key='tri'
        elif re.search('定理 ?[45]|第九节|阶理想',caption):key='rank'
    if key=='center' and re.search('第[一六]节',caption) and target==file('large'):key='six'
    return key


def convert(f,s):
    tick=chr(96)
    def link(m):
        text,path=m.groups()
        if path.startswith(('http:','https:')):return m.group()
        target=(f.parent/path.split('#')[0]).resolve()
        if not target.exists():raise RuntimeError((f,path))
        k=chapter(target,text)
        if k:
            return r'\hyperlink{H'+NUM[k]+'}{'+text.replace('_',r'\_')+'}'
        if re.fullmatch(r'[A-Za-z0-9_./+-]+',text) and '.' in text:
            return tick+text+tick
        return text
    s=re.sub(r'<code>([^<>]+)</code>',lambda m:tick+m[1]+tick,s)
    s=re.sub(r'\[([^\]\n]+)\]\(([^ )\n]+)\)',link,s)
    s=s.replace('；','。')
    return s


def adjust(k,s):
    if '本目录' in s:
        folder=file(k).parent.relative_to(ROOT).as_posix()
        tick=chr(96)
        s=s.replace('本目录',' '+tick+folder+tick+' 目录')
    if k=='main':
        s=s.replace('## 证明\n\n','').replace('### ','## ')
        s=s.replace('## 一、选出一对反射伙伴',r'''\Hfig{groups}{.91}{图 1　正中心分类的最后两组。下标从实轴正向的顶点 0 起，逆时针编号。青、橙两色各表示一份，深色表示另三份的并。色线只标出接触顶点的次序。}

## 一、选出一对反射伙伴''')
        s=s.split('## 如何复核')[0]
        lines=s.splitlines()
        start=next(i for i,x in enumerate(lines) if x.startswith('| 情形'))
        parts=[x[1:-1].split(' | ') for x in lines[start+2:start+6]]
        lines[start:start+6]=['\n\n'.join('**'+a.strip()+'。** '+b.strip() for a,b in parts)]
        s='\n'.join(lines)+'\n\n'+convert(*piece('bridge'))
    if k=='rank':
        s+=r'''

\Hnote{第 18 章另给出只用普通高度定理的证明。在其记号中，取全部旋转后的右端，个数为本文的 $b$。各套给出至少九个独立的顶点差，故可取 $d=9b$，得到所需的 $r_*\ge8b$。}'''
    if k=='tri':
        s=s.replace('## 十二、奇数阶旋转群的数量下界','## 十二、奇数阶字符的两个判据')
        if '**定理 9**' in s:
            s=s.split('**定理 9**')[0]+r'''本节摘取定理 9 证明中关于单个奇数阶字符的判据。用 $m$ 表示实际旋转群的阶。'''+s[s.index('取一份为原型，必要时对调两种定向'):].replace('对一个奇异字符，','对一个奇数阶奇异字符，')
            s=s.replace('### 排除三份对两份的定向','### 三份对两份时的限制')
            s=s.replace('这与总核维数至少为 $8$ 矛盾。','若整个旋转群为奇数阶，才可据此与总核维数至少为 $8$ 矛盾。第 7 章只需字符阶为 $p,3p,9p$ 的情形。由于 $p\\ge11$，这些字符阶均不为五。')
    if k=='h3':
        s=s[:s.index('默认深度上限为九。')]+r'''本章只列正十一边形的复算。观测路径的深度上限为九，参数盒的二分深度另计。16 个初始区间共得到 1,723,552 个叶盒。其中 309 个由重心排除，另 1,723,243 个由清单排除。程序生成了 6,659 张清单，最终分割树用到 6,594 张。不同浮点试探顺序可以产生不同的清单。

在项目根目录中，前两行重新搜索所有角度段。也可直接用后两行从整数分割树验证全部叶盒。后一种做法跳过浮点试探，并用 36 种局部赋值另验布尔矛盾，见 \hyperlink{H30}{第 30 章第六节}。

~~~sh
c++ -std=c++17 -O3 -ffp-contract=off five/h3/verify.cpp -o /tmp/search3
/tmp/search3 11 16
c++ -std=c++17 -O2 five/review/h3.cpp -o /tmp/check3
/tmp/check3 < five/review/h3tree.txt
~~~'''
    if k=='prime':
        s=s.replace('若 $e\\ne0$，则 $m\\ge39270p$。同一阶数下界也适用于定理 30 第四项中 $h\\ge12$ 的情形。','本章只证实位移结论。定理 31 另有关于阶数的数值下界，定理 40 无需用到，故省略。')
    if k=='chord11':
        # All ten modes in the same, current verifier. Keep the full log in
        # the companion archive, including the counts for the special branch.
        s=s[:s.index('存档日志 如下。')]+r'''用相同版本从头复核十组，共查 2,716,966 个结点。其中 1,357,918 个盒由半空间排除，570 个由第五节的 (8) 排除，另有空盒直接裁掉。逐组记录见复核材料中的短弧日志。全部情形均无未决盒，定理 37 得证。'''
    if k=='direct11':
        s=s.replace('运行下面三个程序。','在 '+chr(96)+'oddsmall'+chr(96)+' 目录运行下面三个程序。')
        s=s.replace('同 定理 24 第二至四节，','').replace('证明与定理 24 第三节相同，简述如下。','')
    if k=='negative11':
        s=s.replace('此论证与 定理 24 第三节 相同。','')
    if k=='mixed':
        s=s.replace('这是定理 29 第二节式 (13)、(14) 的反射论证。','')
        s=s.replace('亦见定理 28 第二节。','')
        s=s.replace('对于正十一边形其余分支见五等分索引。','其余分支的衔接见第 1 章。')
    if k=='positive':
        s=s.replace('| 分组及轮次 | 参数 |',r'\Needspace{17\baselineskip}'+'\n\n| 分组及轮次 | 参数 |')
        s=s.replace(r'\pi_s(z)=\Re(R_{-s}z),\qquad C_k=',r'\pi_s(z)=\Re(R_{-s}z),\quad C_k=')
        s=s.replace(r'四项依次加 $(1,0,0),(0,-1,0),(0,0,0),(0,0,-1)$。',r'四项依次加 $(1,0,0)$、$(0,-1,0)$、$(0,0,0)$、$(0,0,-1)$。')
        s=s.replace('沿用前篇的上界',r'''\Hfig{orbit}{.88}{图 2　一列对三行的占用。两行是否被覆盖必须相同。本图只画局部邻接关系，不表示实际角度和距离。}

沿用前篇的上界''')
        s=s.replace('这把前篇用外接圆',r'''\Hfig{projection}{.91}{图 3　五顶点组的投影界。左图中的四个边法向均为两端方向的正组合。右图把 $t$ 转到实轴，橙色禁弧含两个端点，弧外仍须检验其他条件。}

这把前篇用外接圆''')
    if k=='replay':
        flags='-O3 -ffp-contract=off -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all'
        s=s.replace('默认编译参数包括 C++17、\x60'+flags+'\x60。','默认使用 C++17 和下列编译参数。\n\n~~~text\n'+
                    flags.replace(' -fsanitize','\n-fsanitize')+'\n~~~\n\n')
        s=r'''**结论。** 旋转伙伴与第 5 章矛盾。在剩余的反射伙伴中，第 7 章前三类由第 6、8、9 章处理。第四类按第 10 至 13 章只剩正中心的混合型。第 14 章给出两个候选顶点组，第 16 章将它们全部排除。因此定理 40 的反例不存在。

**范围。** 证明使用有限个多边形的边界可加性和给定的五个整体放置。若把可独立移动的碎片任意重组，或允许任意可测原型，问题的假设就发生变化。

'''+s
    if k=='height':
        s=s.replace('本章证明共同归约第九节所需的两个估计。','本章补证第 3 章所需的两个估计。')
        s=re.sub('，已在 .*?中形式化。','。',s)
    if k=='blocks':
        s=r'''下文保留正七边形的数值。取 $\zeta=e^{2\pi i/42}$，$S$ 为共轭，第一、二个放置是恒等映射和一个母图旋转。记第 $j$ 个模式中，保向与反向系数的 $j$ 次幂和分别为 $A_j,B_j$，角度块为
\[
       M_j=\begin{pmatrix} A_j & B_j\\\bar B_j&\bar A_j\end{pmatrix},
       \qquad N=\sum_{j\bmod42}\dim\ker M_j .
\]
在第 5、8 章中改用各自的群阶、角度表及秩下界。所用的共同步骤是用边界矩确定反向系数、消去可逆块和按次数抽取必要条件。末段另给出早期七边形程序的误差推导，十一边形的直接验算见第 30 章第一节。

'''+s
    if k=='six':
        s=s.replace(r'用 \hyperlink{H20}{定理 14 第二节} 的记号，角度表为',
                    r'取 $\zeta=e^{2\pi i/m}$。角度下标记实际系数，反向放置先作共轭再乘该系数。角度表为')
        s=s.replace('只剩 $M$ 类，写','下文的 $M$ 类指中间一份反向的混合组。用第四节的原型与 $u$，写')
        s=s.replace('将五份放置统一记为','记两排下标依次为 $a_i$ 和 $\\beta_i$。将五份放置统一记为')
    if k=='offset':
        s=s.replace('## 三、一处结点的二值状态',r'\Needspace{30\baselineskip}'+'\n\n## 三、一处结点的二值状态')
        s=s.replace(r'这正是 \hyperlink{H20}{定理 16 第四节} 的六阶矩阵。由该处的核计算，',
                    r'由\hyperlink{H09}{第 9 章第一节}中的六阶矩阵消元，令该处的 $U,B$ 分别为这里的 $u,w$，')
        s=s.replace(r'$e=0$ 已在 定理 13 处理，所以以下假设 $e\ne0$。',
                    r'下文的格点求和假设 $e\ne0$。对十一边形，零位移情形见\hyperlink{H09}{第 9 章第一节}。')
    if k=='corners':
        s=s.replace('## 定理 22 所用的局部检验\n\n## 二、有限树上的全部局部赋值','## 四、定理 22 所用的有限树局部赋值')
        s=s.replace('用 定理 8 的连续角度验证 所定义的有限树和相同的四组边，只将每处结点的三点改成 $h$ 点。',
                    r'沿用本章前半的放置式 (1)，以 $\lambda$ 为步长，$Y$ 是前三份的并。下面逐项写出有限树的四组边。')
    if k=='gap':
        s=s.replace('两种情形都给出实际的局部二值赋值，',
                    r'''本章保留原七边形计算的空隙常数，用于说明有理角域的裁剪和有向图的构造。取第 23 章的保向型，假定 $h>42,\ h\ne48$，三个角不成等差数列。第 10 章调用第四节的有向图时无需下面的七边形空隙假设。

原七边形的空隙计算从一个实际的局部二值赋值出发，其中''')
    if k=='center':
        s=s.replace('同处也给出下标的同余限制。','')
        s=s.replace(r'$h/3\ge4$',r'$h/3\ge3$')
        s=s.replace('因为 $h$ 奇且 $h>3$，','因为 $3$ 整除 $h$ 且 $h$ 至少为 9，')
        s+=r'''

删列后的分式域核维数至多为 $N-2q\le2h+2$，与本章开头给出的 $r_0$ 下界矛盾。这排除了 $A$ 为实数的可能，故在三份保向的情形 $D$ 为实，$A$ 非实。'''
    if k=='shortarc':
        s=s.replace('## 二、有向步长的记号',r'''## 二、有向步长的记号

从这里起，两个保向角用 $a/h,-b/h$ 周表示，$a,b>0$，$D=a+b$。第 12 章使用下一节引理时，已知 $a\ne b$，并在反设下有 $D/h<2/33$。这一步不需要七边形的角度分类。''')
        s=s.replace(r'\tag{1}'+'\n'+r' \end{aligned}',r'\end{aligned}\tag{1}')
        s=s.replace('使用 定理 24 的放置和式 (1)，','用上面的式 (1)，')
        s=r'''这一章中，$S$ 是复共轭，$\eta=\exp(2\pi i/h)$，$Y$ 为 $c+\eta^a W,c+\eta^b W,c+SW$ 的并。保留有符号下标 $a,b$。原证明采用七边形，在第 12 章中由定理 30 和第 10、11 章提供所需的群阶与张成条件。

'''+s
    if k=='chord':
        s=s.replace('乘数非零，因为定理 22 排除 $a=b$。',r'乘数非零，因为假设 $a\ne b$。')
        s=s.replace(r'由 \hyperlink{H26}{定理 25} 和假设，', '以下七边形算例取 ')
        s=s.replace('由 定理 24 第三节，','此例还假定')
        s=s.replace(r'而由 \hyperlink{H24}{定理 21 第四节}，', '而此例另假设 ')
        s=s.replace('与定理 24 的推导相同，','由相对中心的辐角，')
        s=r'''取第 26 章的混合型，现将两个有向步长改记为 $a,-b$，其中 $a,b>0$，$a\ne b$，$a,b$ 模六相等且为单位。第一节只用二值方程。第二至六节以七边形、负中心和 $(a+b)/h<2/7$ 为例，解释第 12 章引用的弦方向和裁剪规则。十一边形的假设、分组和常数均由第 12 章另行推导。

'''+s
    return s


def texbody(k,raw):
    fmt='markdown+raw_tex+tex_math_dollars+tex_math_single_backslash-simple_tables-multiline_tables-implicit_figures'
    p=subprocess.run(['pandoc','-f',fmt,'-t','latex','--syntax-highlighting=none','--wrap=none'],
                  input=raw,text=True,capture_output=True,check=True)
    if p.stderr:print(k,p.stderr[:400])
    s=re.sub(r'\\label\{[^{}]*\}', '',p.stdout)
    s=re.sub(r'\\textbf\{((?:定理|主定理|引理|命题)[^{}]{0,40})\}',r'\\Hclaim{\1}',s)
    s=s.replace(r'\subsection{',r'\subsection*{').replace(r'\subsubsection{',r'\subsubsection*{')
    s=s.replace('ℝ',r'\ensuremath{\mathbb R}').replace('−',r'\ensuremath{-}')
    # The tables in this volume fit on a single page. Preserve the header,
    # full body and total as a unit. Reject unexpected Pandoc table formats.
    def table(m):
        t=m.group(1)
        marker='\\endhead\n\\bottomrule\\noalign{}\n\\endlastfoot\n'
        if t.count(marker)!=1 or t.count('\n')>30:raise ValueError((k,t))
        return (r'\par\noindent\begin{minipage}{\linewidth}\small\centering\begin{tabular}'
                +t.replace(marker,'')+r'\bottomrule\end{tabular}\par\end{minipage}\par')
    s=re.sub(r'\\begin\{longtable\}\[\](.*?)\\end\{longtable\}',table,s,flags=re.S)
    if r'\begin{longtable}' in s:raise ValueError(k)
    s=s.replace(r'\begin{verbatim}',r'\par\noindent\begin{minipage}{\linewidth}\begin{verbatim}')
    s=s.replace(r'\end{verbatim}',r'\end{verbatim}'+'\n'+r'\end{minipage}\par')
    return s


def render(work,passes):
    if passes < 1:raise ValueError('passes')
    work.mkdir(exist_ok=True,parents=True)
    draw(work)
    out=[(HERE/'layout.tex').read_text(),r'''
\begin{document}
\pagenumbering{roman}
\thispagestyle{empty}\hypertarget{title}{}\bookmark[level=0,dest=title]{正十一边形的全等五分}
\noindent\makebox[\textwidth][c]{\smash{\raisebox{-\dimexpr\paperheight-24mm-\topskip\relax}{\includegraphics[width=\paperwidth]{front.pdf}}}}\null
\clearpage\hypertarget{outline}{}\bookmark[level=0,dest=outline]{证明索引}
{\color{ink}\sffamily\bfseries\fontsize{21pt}{27pt}\selectfont 证明索引\par}
\vspace{1.1mm}
{\color{grey}\sffamily\small 点击章名或页码跳转。页脚标题返回本页。另见\hyperlink{outline-app}{附录索引及复核说明}。\par}
\begingroup\linespread{1.10}\selectfont\setlength{\parskip}{4pt}''']
    for title,items in CHAPTERS:
        if title.startswith('附录一'):
            out.append(r'''\endgroup\clearpage\hypertarget{outline-app}{}\bookmark[level=0,dest=outline-app]{附录索引}
{\color{ink}\sffamily\bfseries\fontsize{21pt}{27pt}\selectfont 附录索引\par}
\vspace{1.1mm}
{\color{grey}\sffamily\small 前两篇附录给出共同引理。校订及核验范围见第 28 至 30 章。\par}
\begingroup\linespread{1.10}\selectfont\setlength{\parskip}{4pt}''')
        out.append(r'\Hgn{'+title+'}')
        for key,title,kind,desc in items:
            out.append(r'\Hentry{'+NUM[key]+'}{'+title+'}{'+kind+'}')
    out.append(r'''\endgroup
\vspace{4mm}
\Hnote{各篇的定理与式号沿用原编号。第 1 章第四节逐项说明共同引理在十一边形中的用法，第 17 章给出复算命令和记录。}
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
    os.environ['SOURCE_DATE_EPOCH']=str(calendar.timegm((2026,12,28,0,0,0)))
    render(args.work.resolve(),1 if args.proof else 2)
    if not args.proof:
        OUTPUT.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(args.work/'proof.pdf',OUTPUT)
        print(OUTPUT)
