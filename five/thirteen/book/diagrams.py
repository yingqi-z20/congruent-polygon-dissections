"""Vector figures for Theorem 41. Geometry is in thirteenths of a turn."""
from math import sin, cos, tau
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'book'))
from figures import Sheet, A4, dark, teal, clay, line, soft, muted, orbit
from reportlab.lib.colors import HexColor as rgb


def R(t):
    return complex(cos(tau*t/13),-sin(tau*t/13))


def sheet(work,key,w,h):
    s=Sheet(work,key,w,h)
    s.p.setTitle('正十三边形的全等五分')
    return s


def arc(s,O,r,l,u,col,width):
    s.p.setLineWidth(width)
    s.p.setStrokeColor(rgb(col))
    x,y=s.xy(O)
    s.p.arc(x-r,y-r,x+r,y+r,360*l/13,360*(u-l)/13)


def polygon(s,O,r,e,cover=False):
    # e=0, X doubled indices 2,...,12. e=1, X indices 3,...,13.
    pts=[O+r*R(i+e/2) for i in range(13)]
    s.area(pts,'#F9FCFB',line,1.4)
    s.stroke(O-(.94 if e else 1.23)*r,O+(1.21 if e else .96)*r,line,.85,[3,3])
    s.text(O-1.18*r-(11j if e else 5j),'S',11.5,'It',muted,'c')
    s.dot(O,1.7)
    s.text(O-7+15j,'O',11,'It',muted)
    for i in range(1,6):
        s.stroke(pts[i],pts[i+1],teal,3)
        s.stroke(pts[-i-e],pts[-i-e-1],clay,3)
    c=O+.37*r
    s.dot(c,2.5,dark)
    s.text(c+15j,'c',12,'It',dark,'c')
    if cover:
        for i in (1,6):
            s.stroke(O,pts[i],teal,1.0,[3,4])
            s.stroke(O,pts[-i],clay,1.0,[3,4])
        arc(s,O,.27*r,1,6,teal,1.3)
        arc(s,O,.27*r,-6,-1,clay,1.3)
    for i,z in enumerate(pts):
        idx=2*i+e
        if min(idx,26-idx)<=e:
            color=dark
        elif idx<13:
            color=teal
        else:
            color=clay
        rad=5 if cover else 3.8
        s.dot(z,rad,color,'#FFFFFF',1)
        if idx==13:
            s.dot(z,rad+1,teal)
            s.dot(z,rad-1,clay,'#FFFFFF',.6)
        a=O+(r+(19 if cover else 14))*R(idx/2)+3.5j
        if cover:
            s.sub(a-4,'p',i,13,color)
        else:
            s.text(a,idx,10,'Num',dark if idx==13 else color,'c')
    size=18 if cover else 13
    s.text(O+.57*r*R(3.5+e/2)+5j,'X',size,'It',teal,'c')
    s.text(O+.57*r*R(-3.5-e/2)+5j,'SX',size,'It',clay,'c')
    s.text(O+.72*r-5j,'Y',size,'It',dark,'c')


def front(work):
    w,h=A4
    s=sheet(work,'front',w,h)
    s.text(51+52j,'正多边形的全等分割',11.4,'Bold',teal)
    s.text(178+52j,'13   /   5',10.3,'Tag',muted)
    s.text(w-51+52j,'计算机辅助证明稿',11,'Bold',muted,'r')
    s.stroke(51+67j,w-51+67j,teal,1.4)
    s.text(49+127j,'正十三边形不能分成',33,'Bold')
    s.text(49+174j,'五份全等的有限多边形并',33,'Bold')
    s.text(51+216j,'允许各份不连通、有孔洞，允许整体反射。',14,'CN',teal)
    polygon(s,w/2+445j,162,0,True)
    s.text(w/2+662j,'混合型的一种候选接触关系',11.8,'Bold',dark,'c')
    s.text(w/2+684j,'两条色链各含六个顶点。虚线标出角跨度，图中没有假设分割线的形状。',10.4,'CN',muted,'c')
    s.stroke(51+721j,w-51+721j,line,.85)
    s.text(51+752j,'审阅提示',10.8,'Bold',clay)
    s.text(120+752j,'第 1 章给出证明全貌，第 12 至 15 章补全最后两个分支。',10.8)
    s.text(120+773j,'正文与有限检验共同构成论证，全稿尚待独立审阅。',10.8)
    s.text(51+811j,'2026.12.29',9.7,'Tag',muted)
    s.text(w-51+811j,'定理 41     /     研究合编本',10,'Bold',teal,'r')
    s.end()


def contacts(work):
    s=sheet(work,'groups',510,275)
    for x,e in [(124,0),(386,1)]:
        polygon(s,x+112j,87,e)
        s.text(x+243j,'正中心坐标' if not e else '原负中心坐标转半周',11.5,'Bold',teal,'c')
        s.text(x+265j,'(J, d) = ('+str(e)+', 5)',12,'It',dark,'c')
    s.end()


def flags(work):
    s=sheet(work,'directions',500,244)
    alpha,gamma=.30,-.30
    s.text(121+17j,'外法向弧',12,'Bold',dark,'c')
    s.text(379+17j,'同一点的内切锥',12,'Bold',dark,'c')
    s.stroke(248+8j,248+230j,line,.75)
    O=39+123j
    s.stroke(O-10,O+175,line,1,[3,4])
    for cent,c,r in [(alpha,teal,132),(gamma,clay,149)]:
        for shift in (-.5,.5):
            s.stroke(O,O+r*R(cent+shift),c,.8,[3,2.5])
        s.stroke(O,O+r*R(cent),c,1.6)
        arc(s,O,r,cent-.5,cent+.5,c,4)
        a=O+(r+16)*R(cent)+4j
        s.text(a,'α' if cent>0 else 'γ',14,'It',c,'c')
    s.area([O]+[O+98*R(alpha-.5+.4*i/40) for i in range(41)],'#DCE9F1')
    arc(s,O,98,alpha-.5,gamma+.5,dark,2)
    s.dot(O,2.6)
    s.text(O-1+20j,'w',13,'It',dark,'c')
    z=423+123j
    s.area([z]+[z+91*R(4.05+4.90*i/70) for i in range(71)],soft)
    arc(s,z,91,4.05,8.95,line,1)
    for cent,c,side in [(alpha,teal,1),(gamma,clay,-1)]:
        for sign in (1,-1):
            u=cent+(3.75 if sign==1 else 9.25)
            ok=sign==side
            s.stroke(z,z+(87 if ok else 77)*R(u),c,2.1 if ok else 1,[2,3] if not ok else None)
            if ok:
                pt=z+83*R(u)-49+3j
                s.text(pt-4,'α' if side>0 else 'γ',13,'It',c,'c')
                s.text(pt+9,'+' if side>0 else '−',11,'Tag',c,'c')
    s.dot(z,2.6)
    s.text(z+15+4j,'w',13,'It',dark,'c')
    s.text(121+234j,'公共弧长为正，接触点必须相同',10,'CN',muted,'c')
    s.text(379+234j,'浅色区域为两个内切锥的交集',10,'CN',muted,'c')
    s.end()


def draw(work):
    front(work)
    contacts(work)
    flags(work)
    orbit(work)

