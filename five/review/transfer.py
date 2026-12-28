"""Check the actual intermediate inputs to the last two cases of Theorem 40.

By default check the archive with Python's standard library. With --replay
rebuild the two drivers and send just ONE domain to each new process. This
changes batching, and does not share solver state or the Python replay code.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from typing import NamedTuple

ROOT=Path(__file__).resolve().parents[2]
PATH=ROOT/'复核记录'/'十一边形'/'续算域.tsv'
HEAD='pair\trow\tstage\tchild\tdata\n'
COUNTERS='domains tiny shifts near trials nodes probes over'.split()
F=2**20
N=11*F


def check(ok,where):
    if not ok:
        raise ValueError(where)


def det(a,b,p):
    return ((b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0]))


def sign(x):
    return (x>0)-(x<0)


class Cell(NamedTuple):
    side:int
    gap:int
    verts:tuple
    bands:tuple

    def dim(self):
        return min(2,len(self.verts)-1)

    def edges(self):
        v=self.verts
        return zip(v,v[1:]+v[:1])

    def center(self):
        return tuple(sum(q)/len(self.verts) for q in zip(*self.verts))

    def contains(self,p,strict):
        a=self.verts[0]
        if self.dim()==0:
            return p==a
        b=self.verts[1]
        if self.dim()==1:
            j=int(b[0]==a[0])
            t=(p[j]-a[j])/(b[j]-a[j])
            return not det(a,b,p) and (0<t<1 if strict else 0<=t<=1)
        s=sign(det(a,b,self.center()))
        return all(s*det(x,y,p)>=0 and (not strict or det(x,y,p)) for x,y in self.edges())

    def child(self,other):
        # For a convex cell it suffices to put the vertices in the closed
        # parent and one strict convex combination in its relative interior.
        check(not (other.side & ~self.side),(self,other))
        check(all(self.contains(p,False) for p in other.verts) and
              self.contains(other.center(),True),('outside parent',self,other))
        check(all(any(a<=x<y<=b for a,b in self.bands) for x,y in other.bands),
              ('band outside parent',self,other))


def parse(s,kind):
    raw=s.split(' ')
    check(raw[0]==kind and raw.count('T')==1,s)
    marker=raw.index('T')
    data=[int(t) for t in raw[1:marker]]
    times=[int(t) for t in raw[marker+1:]]
    side=data.pop(0) if kind=='edge' else 3
    check(side in ([1,2] if kind=='edge' else [3]),s)
    d,gap,*pts=data
    check(0<gap<=N and pts and len(pts)%3==0 and times and len(times)%2==0,s)
    bands=tuple(zip(times[::2],times[1::2]))
    end=-1
    for l,r in bands:
        check(end<l<r<=N,('bands',s))
        end=r
    verts=[]
    for x,y,w in zip(pts[::3],pts[1::3],pts[2::3]):
        check(w>0 and 0<=x<=y and x+y<=11*w and gcd(x,y,w)==1,s)
        verts.append((Q(x,w),Q(y,w)))
    cell=Cell(side,gap,tuple(verts),bands)
    check(d==cell.dim() and len(set(verts))==len(verts),s)
    a,b=cell.center()
    check(0<a<b and a+b<11,s)
    if d==2:
        # All other vertices lie strictly on the same side of each edge.
        # This checks convexity and cyclic order, even for long polygons.
        signs={sign(det(x,y,p)) for x,y in cell.edges() for p in verts if p not in (x,y)}
        check(signs in ({1},{-1}),('polygon',s))
    if d==1:
        x,y,w,z,t,u=pts
        i,j,k=y*u-t*w,w*z-u*x,x*t-z*y
        g=gcd(i,j,k)
        check((i+j)%(6*g)==0 and not all(3*(x+y) in (11,22) and x+y==a+b for x,y in verts),s)
    if d==0:
        x,y,w=pts
        g=gcd(x,y,11*w)
        A,B,h=x//g,y//g,11*w//g
        check(h>=18 and h%6==0 and A%6==B%6 and gcd(A,6)==1 and 3*(A+B)%h,s)
    return cell


def originals():
    with (ROOT/'five'/'positive'/'logs'/'trace.tsv').open() as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    result=[]
    pos=0
    for key,n in [('04',588),('13',960)]:
        lines=(ROOT/'five'/'mixed'/'logs'/(key+'.txt')).read_bytes().splitlines(True)
        check(len(lines)==n+1,key)
        for j,line in enumerate(lines[:-1],1):
            r=rows[pos]
            check(r['pair']==key and r['row']==str(j) and int(r['open'])==0 and
                  r['sha256']==sha256(line).hexdigest() and line.endswith(b'\n'),(key,j))
            payload=line[:-1].decode('ascii')
            result.append((r,payload,parse(payload,'open')))
            pos+=1
    check(pos==len(rows),pos)
    return result


def run_one(cmd,src,stage,key):
    p=sp.run(cmd,input=src+'\n',capture_output=True,text=True)
    lines=p.stdout.splitlines()
    check(lines and not p.stderr,(key,p.returncode,p.stderr[-500:]))
    tail=lines.pop()
    check(p.returncode==int(bool(lines)),(key,p.returncode,tail))
    if stage=='resume':
        regex=r'subset m=0 d=4 jobs 1 blocks \d+ trials \d+'
    else:
        regex=f'scan m {key[0]} jobs 1'+''.join(rf' {x} (\d+)' for x in COUNTERS)
    m=re.fullmatch(regex+rf' open {len(lines)} cpu [0-9.]+',tail)
    check(m,(key,tail))
    return lines,Counter(dict(zip(COUNTERS,map(int,m.groups()))))


def rowcheck(item,binpath):
    r,src,_=item
    key=r['pair']
    pre=int(r['resume'])
    check(pre in (0,1) and (not pre or key=='04'),r)
    first=[src]
    if pre:
        first,_=run_one([binpath/'resume','0','4','64','7','9'],src,'resume',key)
    check(len(first)==int(r['scan_input']),r)
    flags=['0','128','3','8','88','200'] if key=='04' else ['1','64','3','8','50','128']
    counts=Counter()
    retry=[]
    for line in first:
        more,data=run_one([binpath/'scan',*flags],line,'first',key)
        counts.update(data)
        retry.extend(more)
    check(len(retry)==int(r['retry']) and (not retry or key=='13'),r)
    for line in retry:
        more,data=run_one([binpath/'scan','1','128','4','8','130','300'],line,'second',key)
        counts.update(data)
        check(not more,(r,more))
    check(all(int(r[k])==counts[k] for k in COUNTERS),('batching changed',r,counts))
    return first if pre else [],retry


def generate(items,args):
    with TemporaryDirectory(prefix='unbatched-') as td:
        here=Path(td)
        for sub,name in [('mixed','resume'),('positive','scan')]:
            sp.run([args.cxx,'-std=c++17','-O3','-Wall','-Wextra','-ffp-contract=off',
                    '-D_GLIBCXX_ASSERTIONS','-fno-sanitize-recover=all',
                    '-fsanitize=address,undefined' if args.asan else '-fsanitize=undefined',
                    ROOT/'five'/sub/(name+'.cpp'),'-o',here/name],check=True)
        data=[HEAD]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for idx,out in enumerate(pool.map(lambda item:rowcheck(item,here),items),1):
                r=items[idx-1][0]
                if idx%150==0 or idx in (588,len(items)):
                    print('verified',idx,'of',len(items),file=sys.stderr,flush=True)
                for stage,lines in zip(['resume','retry'],out):
                    for n,payload in enumerate(lines,1):
                        data.append(f"{r['pair']}\t{r['row']}\t{stage}\t{n}\t{payload}\n")
        return ''.join(data)


def summarize(items,data):
    it=iter(data.splitlines(keepends=True))
    check(next(it)==HEAD,'header')
    dim=Counter()
    bands=Counter()
    groups=Counter()
    gap=Counter()
    order=['04','13','resume','retry']
    batches=solos=0
    for r,_,base in items:
        key=r['pair']
        bands[key]+=len(base.bands)
        dim[key,base.dim()]+=1
        pre=int(r['resume'])
        n=int(r['scan_input'])
        m=int(r['retry'])
        check(pre in (0,1) and n>=0 and m>=0 and (pre or n==1) and (not pre or key=='04')
              and (not m or key=='13'),r)
        batches+=pre+int(n>0)+int(m>0)
        solos+=pre+n+m
        for stage,count,kind in [('resume',n if pre else 0,'open'),('retry',m,'edge')]:
            if count:
                groups[stage]+=1
            for j in range(1,count+1):
                line=next(it).split('\t')
                check(line[:-1]==[key,r['row'],stage,str(j)] and line[-1].endswith('\n'),line)
                child=parse(line[-1][:-1],kind)
                base.child(child)
                gap[stage,sign(child.gap-base.gap)]+=1
                if stage=='retry':
                    check(child.gap<=base.gap,line)
                dim[stage,child.dim()]+=1
                bands[stage]+=len(child.bands)
    check(next(it,None) is None,'extra data')
    check(batches==1573 and solos==1652 and groups=={'resume':17,'retry':8},(batches,solos,groups))
    for name in order:
        print(name,'dim0',dim[name,0],'dim1',dim[name,1],'dim2',dim[name,2],'bands',bands[name])
    for name in order[2:]:
        print(name,'parents',groups[name],'gap smaller/equal/larger',*(gap[name,j] for j in (-1,0,1)))
    print('batched calls',batches,'one-domain calls',solos)


def row_flag(parser):
    parser.add_argument('--row',action='append',nargs=2,metavar=('PAIR','NUMBER'),
                        help='only these one-based input rows, e.g. --row 13 13 --row 04 182')


def select(items,pairs):
    keys={tuple(k) for k in pairs}
    selected=[v for v in items if (v[0]['pair'],v[0]['row']) in keys]
    check(len(selected)==len(keys)==len(pairs),('duplicate or unknown row',pairs))
    return selected


def selected_rows(items,args):
    # Authenticate the input rows and check the complete hand-off table
    # first. If requested, only the selected rows invoke the C++ programs.
    from contextlib import redirect_stdout
    data=PATH.read_bytes().decode('ascii')
    with redirect_stdout(sys.stderr):
        summarize(items,data)
    todo=select(items,args.row)
    chosen={(r['pair'],r['row']) for r,_,_ in todo}
    lines=[line for line in data.splitlines(keepends=True)[1:]
           if tuple(line.split('\t',2)[:2]) in chosen]
    if args.replay:
        check(generate(todo,args)==HEAD+''.join(lines),'selected outputs differ')
    print('selected rows only',len(todo),'replayed' if args.replay else 'archive')
    for r,raw,c in todo:
        k,j=r['pair'],r['row']
        print('pair',k,'row',j,'sha256',r['sha256'])
        print(raw)
        print('dim',c.dim(),'G',Q(c.gap,F),'vertices',*(f'({x},{y})' for x,y in c.verts))
        print('t',*(f'[{Q(l,F)},{Q(h,F)}]' for l,h in c.bands))
        for line in lines:
            if line.startswith(k+'\t'+j+'\t'):
                print(line.rstrip('\n'))
        print(*(name+' '+r[name] for name in ['resume','scan_input','retry',*COUNTERS,'open']))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--replay',action='store_true')
    row_flag(p)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--cxx',default='c++')
    p.add_argument('--asan',action='store_true')
    p.add_argument('--save',type=Path,help='write a fresh TSV; requires --replay')
    args=p.parse_args()
    check(args.jobs>0 and (args.replay or not (args.save or args.asan)),'flags')
    items=originals()
    if args.row:
        check(not args.save,'--save requires the full table')
        return selected_rows(items,args)
    if args.replay:
        text=generate(items,args)
        summarize(items,text)
        if args.save:
            with args.save.open('x',encoding='ascii',newline='') as f:
                f.write(text)
        else:
            check(text.encode('ascii')==PATH.read_bytes(),'TSV differs')
    else:
        summarize(items,PATH.read_bytes().decode('ascii'))


if __name__=='__main__':
    main()
