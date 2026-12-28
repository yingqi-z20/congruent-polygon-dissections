"""Vector cover and mathematical diagrams for the undecagon manuscript."""
from pathlib import Path
from math import sin,cos,tau,pi
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as rgb
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

dark,teal,clay,blue = '#12334A','#02685F','#AB4821','#285581'
muted,line,soft,grey = '#4B6573','#9DBFC3','#EAF4F1','#E3EAED'
fonts=Path('/System/Library/Fonts')
for key,file,sub in [('CN','STHeiti Light.ttc',1),('Bold','STHeiti Medium.ttc',1),
        ('Tag','Supplemental/Arial Bold.ttf',0),('Num','Supplemental/Georgia.ttf',0),
        ('It','Supplemental/Georgia Italic.ttf',0)]:
    pdfmetrics.registerFont(TTFont(key,str(fonts/file),subfontIndex=sub))


class Sheet:
    def __init__(self,work,key,w,h):
        self.p=Canvas(str(work/(key+'.pdf')),pagesize=(w,h),invariant=True)
        self.p.setTitle('正十一边形的全等五分')
        self.w,self.h=w,h
        self.p.setLineCap(1)
        self.p.setLineJoin(1)

    def xy(self,z):
        return z.real,self.h-z.imag

    def stroke(self,z,w,c=line,v=.7,dash=None):
        p=self.p
        p.setStrokeColor(rgb(c))
        p.setLineWidth(v)
        if dash:p.setDash(dash)
        p.line(*self.xy(z),*self.xy(w))
        if dash:p.setDash()

    def area(self,points,fill,border=None,v=1):
        p=self.p
        path=p.beginPath()
        path.moveTo(*self.xy(points[0]))
        for z in points[1:]:
            path.lineTo(*self.xy(z))
        path.close()
        p.setFillColor(rgb(fill))
        if border:
            p.setLineWidth(v)
            p.setStrokeColor(rgb(border))
        p.drawPath(path,stroke=int(bool(border)),fill=1)

    def dot(self,z,r,c=dark,outline=None,v=.8):
        self.p.setFillColor(rgb(c))
        if outline:
            self.p.setLineWidth(v)
            self.p.setStrokeColor(rgb(outline))
        self.p.circle(*self.xy(z),r,fill=1,stroke=int(bool(outline)))

    def arc(self,z,r,a,b,c=line,v=.8,dash=None):
        p=self.p
        x,y=self.xy(z)
        p.setStrokeColor(rgb(c))
        p.setLineWidth(v)
        if dash:p.setDash(dash)
        p.arc(x-r,y-r,x+r,y+r,360*a/11,360*(b-a)/11)
        if dash:p.setDash()

    def text(self,z,txt,size=11,face='CN',color=dark,align='l'):
        p=self.p; txt=str(txt)
        p.setFillColor(rgb(color))
        p.setFont(face,size)
        x,y=self.xy(z)
        width=pdfmetrics.stringWidth(txt,face,size)
        x-={'c':.5,'r':1,'l':0}[align]*width
        if not (-.1<=x and x+width<=self.w+.1 and 0<y<=self.h):
            raise ValueError((txt,x,y,width))
        missing=[a for a in txt if ord(a) not in pdfmetrics.getFont(face).face.charWidths and not a.isspace()]
        if missing:raise ValueError((txt,missing))
        p.drawString(x,y,txt)

    def sub(self,z,letter,j,size=12,c=muted):
        self.text(z,letter,size,'It',c,'c')
        self.text(z+.4*size+.22j*size,j,.68*size,'Num',c)

    def end(self):
        self.p.showPage()
        self.p.save()


def R(a):
    return complex(cos(tau*a/11),-sin(tau*a/11))


def contact(s,z,r,m,labels=False):
    verts=[z+r*R(i) for i in range(11)]
    s.area(verts,'#F9FCFB')
    s.arc(z,r,0,11,line,.65,[2.6,3.2])
    s.stroke(z-r*1.28,z+r,line,.9,[5,3])
    s.dot(z,1.7)
    s.text(z-5+13j,'O',9.4,'It',muted)
    s.text(z-r*1.16-5j,'S',11,'It',muted,'c')
    def mark(i):
        if m<i<=5:return teal
        if 5<i<11-m:return clay
        return dark
    for i,v in enumerate(verts):
        nxt=(i+1)%11
        same=mark(i)==mark(nxt) and mark(i)!=dark
        s.stroke(v,verts[nxt],mark(i) if same else muted,2.65 if same else 1.1)
    for i,v in enumerate(verts):
        c=mark(i)
        s.dot(v,r*.038,c,'#FFFFFF',.95)
        a=z+(r+(17 if labels else 14))*R(i)+3j
        if labels:s.sub(a-3,'p',i,12,c)
        else:s.text(a,i,9,'Num',c,'c')
    for side,k,col in ((1,(m+6)/2,teal),(-1,-(m+6)/2,clay)):
        a=z+(r*.61)*R(k)
        s.text(a+5j,'X' if side==1 else 'SX',16 if labels else 12,'It',col,'c')
    s.text(z+r*.60-6j,'Y',16 if labels else 12,'It',dark,'c')


def cover(work):
    w,h=A4
    s=Sheet(work,'front',w,h)
    s.text(54+52j,'平面剖分研究',11,'Bold',teal)
    s.text(149+52j,'/    11    ×    5',10,'Tag',muted)
    s.text(w-54+52j,'计算机辅助证明稿',10.6,'Bold',muted,'r')
    s.stroke(54+67j,w-54+67j,teal,1.35)
    s.text(52+130j,'正十一边形不能分成',33,'Bold')
    s.text(52+177j,'五份全等的有限多边形并',33,'Bold')
    s.text(54+219j,'允许反射、孔洞和不连通，每份整体作一次等距变换。',13,'CN',teal)
    contact(s,w/2+445j,159,1,True)
    s.text(w/2+655j,'正中心分支中的四顶点接触条件',11.2,'Bold',dark,'c')
    s.text(w/2+677j,'色点表示各份与母图顶点的接触关系。图中未画分割线。',10.5,'CN',muted,'c')
    s.stroke(54+716j,w-54+716j,line,.9)
    s.text(54+743j,'审阅范围',11,'Bold',clay)
    s.text(125+743j,'正文给出分支归约与有限检验。附录收录共同引理和复核说明。',10.8)
    s.text(125+764j,'结论尚待独立审阅，整条证明未作形式化验证。',10.8)
    s.text(54+808j,'2026.12.28',9.7,'Tag',muted)
    s.text(w-54+808j,'定理 40     /     研究合编本',9.9,'Bold',teal,'r')
    s.end()


def contacts(work):
    s=Sheet(work,'groups',492,256)
    for x,m,n in [(121,1,'960'),(371,0,'588')]:
        contact(s,x+109j,86,m)
        s.text(x+231j,'(1, 3)' if m else '(0, 4)',13,'Num',dark,'c')
        s.text(x+251j,'顶点接触数 '+str(5-m)+'    /    初始域 '+n,10.7,'CN',muted,'c')
    s.end()


def orbit(work):
    s=Sheet(work,'orbit',480,174)
    # Local incidence chart. Coordinates are coefficients of a and -b.
    for side,x in [(1,121),(-1,359)]:
        z=x+78j
        color=teal if side==1 else clay
        d1=complex(43,-29)*side
        d2=complex(43,29)*side
        s.area([z,z+d1,z+d2],soft if side==1 else '#F9EDE8')
        for u in [z+d1,z+d2,z]:
            s.stroke(u,z+d1,color,1.3)
            s.stroke(u,z+d2,color,1.3)
        for u,sign,label in [(z,-side,'s'),(z+d1,side,'s + a' if side==1 else 's − a'),
                             (z+d2,side,'s − b' if side==1 else 's + b')]:
            s.dot(u,10,color if sign==1 else '#FFFFFF',color,1.3)
            s.text(u+3.9j,'+' if sign==1 else '−',13,'Tag',('#FFFFFF' if sign==1 else color),'c')
            s.text(u+(-side*24 if u==z else side*33)+4j,label,12,'It',dark,'c')
        s.text(x+16j,'选中正列' if side==1 else '选中负列',11.5,'Bold',color,'c')
        s.text(x+152j,'占用 s 处的负行与另两处正行' if side==1 else '占用 s 处的正行与另两处负行',10,'CN',muted,'c')
    s.stroke(240+3j,240+158j,line,.6)
    s.end()


def projection(work):
    s=Sheet(work,'projection',487,223)
    z=128+107j; r=84
    s.arc(z,r,0,11,line,.75,[3,3])
    s.area([z]+[z+r*R(k/20) for k in range(-40,41)],soft)
    s.stroke(z-98,z+110,line,.65)
    for e in (-1,1):
        v=z+r*R(2*e)
        s.stroke(z,v,teal,1.7)
        s.dot(v,3.7,teal)
        s.sub(v-14-8j*e+3j,'R',str(2*e).replace('-','−'),12,teal)
        for j in (.5,1.5):
            x=z+r*R(e*j)
            s.stroke(z,x,blue,1)
            s.dot(x,2.2,blue)
            s.text(z+(r+16)*R(e*j)+3j,('' if e==1 else '−')+str(j),10,'Num',blue,'c')
    s.dot(z,2.2,dark)
    s.text(z-12+4j,'O',11,'It',muted,'c')
    s.text(12+213j,'端点方向与中间四个边法向',10.6,'CN',muted)
    z=373+107j; r=84
    s.arc(z,r,0,11,line,1)
    s.arc(z,r,-2,2,clay,5)
    for k in [-2,-1,0,1,2]:
        d=R(k)
        s.stroke(z+(r-5)*d,z+(r+5)*d,dark,.9)
        if k%2==0:s.text(z+(r+17)*d+3j,['t − 2','t','t + 2'][k//2+1],10.6,'It',clay,'c')
    s.text(z+3j,'Q',14,'It',dark,'c')
    s.text(z+9+6j,'s',10,'It',dark)
    s.text(373+213j,'橙弧上的标记均被排除',10.6,'CN',muted,'c')
    s.end()


def draw(work):
    cover(work)
    contacts(work)
    orbit(work)
    projection(work)
