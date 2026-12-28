"""Check the compiled book, its two indices, bookmarks and link targets."""
import argparse
from pathlib import Path
import re
import subprocess
from collections import Counter
from pypdf import PdfReader

ROOT=Path(__file__).resolve().parents[3]
DEFAULT=ROOT/'output'/'pdf'/'正十三边形的全等五分.pdf'


def check(x,detail):
    if not x:
        raise ValueError(detail)


def pages_text(file):
    text=subprocess.run(['pdftotext','-layout',file,'-'],capture_output=True,check=True).stdout
    return text.decode().rstrip('\n\f').split('\f')


def simple(x):
    return ''.join(x.split())


def inspect(file,log):
    r=PdfReader(file,strict=True)
    text=pages_text(file)
    check(len(text)==len(r.pages),(len(text),len(r.pages)))
    check(r.metadata.title=='正十三边形不能分成五份全等的有限多边形并','title')
    check('计算机辅助证明稿' in simple(text[0]),'cover')
    for phrase in ('1,120','有方向的顶点接触','271,875','630','2,252,087','411,544,100',
                   '六阶矩阵消元','49,781','128,922,141','259,760,564','232,440,865',
                   '18,523,373,284','156,895,821','160,942','混合型的逐项核对'):
        check(phrase in simple(''.join(text)),phrase)
    labels={name:r.get_destination_page_number(dest) for name,dest in r.named_destinations.items()}
    check(labels['outline']==1 and labels['outline-app']==2,'indices')
    pos=[labels[f'H{i:02}'] for i in range(1,28)]
    check(pos[0]==3 and pos==sorted(set(pos)) and pos[-1]<len(text),pos)
    check(len([o for o in r.outline if not isinstance(o,list)])==9,'bookmarks')
    nums=[]
    for o in r.outline:
        if isinstance(o,list):
            for child in o:
                number,title=child.title.split(' ',1)
                n=int(number)
                nums.append(n)
                page=r.get_destination_page_number(child)
                check(page==pos[n-1] and simple(title) in simple(text[page]),child.title)
                index=text[1 if n<18 else 2].splitlines()
                lines=[line for line in index if line.lstrip().startswith(number+' ')]
                check(len(lines)==1 and simple(title) in simple(lines[0]),(number,lines))
                check(int(lines[0].split()[-1])==page-2,(number,page,lines))
    check(nums==list(range(1,28)),nums)
    counts=Counter()
    for i,p in enumerate(r.pages):
        w,h=map(float,(p.mediabox.width,p.mediabox.height))
        check(594<w<597 and 840<h<843,(i,w,h))
        check('??' not in text[i] and '\ufffd' not in text[i],('broken text',i))
        if i>=3:
            check(text[i].strip().split()[-1]==str(i-2),('page label',i))
            check(len(simple(text[i]))>=58,('almost empty page',i+1))
        destinations=[]
        for obj in p.annotations or []:
            a=obj.get_object()
            x,y,u,v=map(float,a['/Rect'])
            check(0<=x<u<=w and 0<=y<v<=h,(i,x,y,u,v))
            check(a['/Subtype']=='/Link',i)
            act=a['/A']
            counts[act['/S']]+=1
            if act['/S']=='/GoTo':
                key=act['/D']
                check(key in labels and 0<=labels[key]<len(text),(i,key))
                destinations.append(key)
            else:
                check(act['/S']=='/URI' and act['/URI'].startswith('https://'),act)
        if i:
            check('outline' in destinations,('return link',i))
        if i in (1,2):
            if i==1:
                check('outline-app' in destinations,'appendix link')
            for n in (range(1,18) if i==1 else range(18,28)):
                key=f'H{n:02}'
                j=destinations.index(key)
                check(labels[destinations[j+1]]==pos[n-1],('index page link',key))
    if log:
        content=log.read_text()
        check('Output written on proof.pdf ('+str(len(text))+' pages)' in content,'build log')
        for bad in ('Overfull','Missing character:', 'undefined references', 'LaTeX Error:',
                    'Rerun to get cross-references right','multiply defined'):
            check(bad not in content,bad)
    print('pages',len(text),'chapters',len(pos),'numbered pages',len(text)-3,
          'internal links',counts['/GoTo'],'external link rectangles',counts['/URI'])
    print('chapter pages',*(i-2 for i in pos))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',type=Path,nargs='?',default=DEFAULT)
    p.add_argument('--log',type=Path)
    args=p.parse_args()
    inspect(args.file,args.log)

