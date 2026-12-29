"""Check the rotation certificates without the C++ search or checker.

No floating point arithmetic. A cutoff in the optional table is only a hint.
The independent check applies that leaf to the whole range above the cutoff
and enumerates all smaller permitted pairs of side count and rotation.
"""
from functools import lru_cache
from itertools import product
from math import gcd
from pathlib import Path
from collections import Counter
import argparse
import sys

if not __debug__:
    raise RuntimeError('enable assertions')
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'oddsmall'))
from verify_constants import check_pi

F = 1 << 16
TURN = 360*F
S = 1 << 22
CROSS = S//64
Q = 1 << 43
UNIT = Q//S
V = 1 << 60
PI0 = 3141592653589793
den = 10**15
stats = Counter()
cache = lru_cache(maxsize=150000)


def up(x, y=Q):
    return -(-x//y)


@cache
def co(a, b):
    """cos(pi*a/b) in units 1/Q, within 2. See the error bounds in the text."""
    a %= 2*b
    if a > b:
        a = 2*b-a
    if 2*a > b:
        return -co(b-a, b)
    x = V*PI0*a//(den*b)
    term = total = V
    for i in range(2, 31, 2):
        term = term*x*x//(V*V*i*(i-1))
        total += (-1 if i%4 else 1)*term
    return total//(V//Q)


def at(a, b):
    # a/b of a turn.
    return co(2*a,b), co(b-4*a,2*b)


# Build relation matrices indexed by the incoming and outgoing bits, then
# compose sets of possible pairs. Endpoints of a chain have free neighbours.
states = [(0,0,0),(0,0,1),(0,1,1),(1,0,1),(1,1,1)]
pairs = list(product(range(2), repeat=2))
mat = [[sum(1<<j for j,(a,b,y) in enumerate(states) if b==v[1] and a==w[0]
            and v[0]+y+w[1]==1) for w in pairs] for v in pairs]
relation = [[[(i,j) for i in range(4) for j in range(4)
              if mat[i][j]&mask and chosen>>(i if side==0 else j)&1]
             for chosen in range(16)] for side in range(2) for mask in range(32)]
left = [[sum(1<<b for b in {j for i,j in relation[m][p]}) for m in range(32)]
        for p in range(16)]
right = [[sum(1<<a for a in {i for i,j in relation[m+32][p]}) for m in range(32)]
         for p in range(16)]


def combine(p,q):
    v = 0
    for i,j in product(range(4),repeat=2):
        if p>>i&1 and q>>j&1:
            v |= mat[i][j]
    return v


join = [[combine(p,q) for q in range(16)] for p in range(16)]


@cache
def rings(kind):
    words=[]
    for a in product(range(2),repeat=6):
        for b in product(range(2),repeat=6):
            w=[]
            for j in range(6):
                y=a[j]+a[j-2]+(a[j-1] if kind==4 else b[j-5])
                z=b[j]+b[j-4]+(b[j-5] if kind==4 else a[j-1])
                if y>1 or y!=z:
                    break
                w.append(1<<states.index((a[j],b[j],y)))
            if len(w)==6:
                words.append(w)
    assert len(words)==16
    @lru_cache(None)
    def project(m):
        value=0
        for w in words:
            if all(a&b for a,b in zip(m,w[1:])):
                value |= w[0]
        return value
    return project


@cache
def planes(n,k):
    out=[]
    for j in range(n):
        u=3+6*j-k*n
        a,b=at(u,6*n)
        out.append((a,b,a-co(1,n)))
    out.sort(reverse=True)
    return out


def check_recipe(kind, mode, cell, seed, n, variant=None):
    # variant is (rotation index, parity) for one finite case.
    l,r,y,z=cell
    t,D,phase,levels,width=seed
    assert 0<=t<TURN and 0<=D<=5*S and phase in (0,1)
    assert 1<=levels<=5 and 1<=width<=8 and levels*width<=32
    y*=UNIT;z*=UNIT;D*=UNIT
    x=up(Q*(PI0+1),n*den)
    x2=up(x*x)
    if variant is None:
        h0,h1=0,up(x*x,2*Q)
        beta_num,beta_den=t,TURN
        alpha_num,alpha_den=l+r,2*TURN
        rad=up((r-l)*(PI0+1)*Q,TURN*den)
        swing=x if phase else 0
    else:
        j,e=variant
        assert l*n<=TURN*j<=r*n and e in (0,1)
        h0,h1=Q-co(1,n)-2,Q-co(1,n)+2
        if phase:
            k=(2*n*t+(1-e)*TURN)//(2*TURN)
            beta_num,beta_den=2*k+e,2*n
        else:
            beta_num,beta_den=t,TURN
        alpha_num,alpha_den=j,n
        rad=swing=0
    if mode==0:
        c0,c1=y,z
        z0,z1=h0*Q//c1,min(2*Q,up(h1*Q,c0))
    else:
        assert mode==1
        c0=h0*Q//z if z else (Q if h0 else 0)
        c1=min(Q//64,up(h1*Q,y)) if y else Q//64
        z0,z1=max(y,64*h0),z
    if c0>c1 or z0>z1:
        return True
    # Additions in coordinates rotated by the accumulated angle. Additions
    # only occur at turns around the off-centre point.
    links={}
    def jump(j,k,m):
        key=j,k,m
        if key not in links:
            a=beta_num*alpha_den+alpha_num*j*beta_den
            b=beta_den*alpha_den
            v,w=at(-6*a-m*b,6*b)
            u,p=at(-6*a-k*b,6*b)
            dr=abs(j)*rad
            def err(other):
                return 4+min(4*Q,2*dr,up((abs(other)+4+dr)*dr))
            links[key]=v-u,w-p,err(w-p),err(v-u)
        return links[key]

    def status(k, p, q, f, h):
        if swing:
            f,h=(f+up((abs(q)+h)*x)+up((abs(p)+f)*x2,2*Q),
                 h+up((abs(p)+f)*x)+up((abs(q)+h)*x2,2*Q))
        p-=D
        lo,hi=p-f,p+f
        v=abs(q)+h
        if 2*lo*Q*Q+c0*(max(0,abs(p)-f)**2+max(0,abs(q)-h)**2)>0:
            return -1
        if 2*(hi+z1)*Q*Q+c1*((abs(p)+f)**2+v*v)<0:
            return 1
        if not phase:
            return 0
        if variant is not None:
            good=True
            for a,b,w in planes(n,k):
                top=a*(hi if a>=0 else lo)+b*q+abs(b)*h
                bot=a*(lo if a>=0 else hi)+b*q-abs(b)*h
                err=2*(abs(p)+f+v)
                bot-=err
                top+=err
                if (w-4)*Q*Q+bot*(c0 if bot>=0 else c1)>0:
                    return -1
                if (w+4)*Q*Q+top*(c1 if top>=0 else c0)>=0:
                    good=False
            return int(good)
        nearest=min(abs(3+6*i-k) for i in (-1,0,1))
        assert 0<=nearest<=3
        numerator=9-nearest**2
        if (2*lo*Q-abs(lo)*x2-2*v*x+2*z0*max(0,numerator*Q//9-x2))>0:
            return -1
        if hi>=0 or 2*lo*c1< -Q*Q:
            return 0
        w=x+up(2*c1*v)
        return int(18*hi*Q*Q+9*abs(hi)*w*w+18*v*w*Q+2*z1*numerator*Q<0)

    ring=rings(kind)
    def node(j,k,p,q,f,h,d,root=False):
        sign=status(k,p,q,f,h)
        if sign<0:
            return 1
        if not d:
            return 31
        def six(i):
            allow=[]
            for offset in range(1,6):
                m=(k+offset)%6
                A,B,E,G=jump(i,k,m)
                allow.append(node(i,m,p+A,q+B,f+E,h+G,d-1))
            return ring(tuple(allow))
        pre=post=15
        for i in range(j-width,j):
            pre=left[pre][six(i)]
            if not pre:
                return int(not sign)
        for i in range(j+width,j,-1):
            post=right[post][six(i)]
            if not post:
                return int(not sign)
        possible=join[pre][post] | int(not sign)
        if possible and root:
            possible &= six(j)
        return possible

    return not node(0,0,0,0,0,0,levels,True)


def split(stream, box, small=False, height=0):
    assert height<=48
    cmd=next(stream).split()
    if cmd[0]=='S':
        assert len(cmd)==6
        yield box,tuple(map(int,cmd[1:]))
    else:
        assert cmd==['1'] or (not small and cmd==['0'])
        k=2*int(cmd[0])
        a,b=list(box),list(box)
        mid=(box[k]+box[k+1])//2
        assert box[k]<mid<box[k+1]
        a[k+1]=b[k]=mid
        yield from split(stream,tuple(a),small,height+1)
        yield from split(stream,tuple(b),small,height+1)


def large(path):
    with path.open() as data:
        for mode in (0,1):
            for kind in (2,4):
                for i in range(0,360,10):
                    assert tuple(map(int,next(data).split()))==(401,kind,mode,i,i+10)
                    for d in range(i,i+10):
                        box=(d*F,(d+1)*F,0 if mode else CROSS,2*S)
                        for cell,seed in split(data,box):
                            yield kind,mode,cell,seed
        assert not data.read().strip()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log',type=Path,default=ROOT/'复核记录'/'旋转伙伴')
    parser.add_argument('--part',type=int,default=0)
    parser.add_argument('--parts',type=int,default=1)
    parser.add_argument('--large-only',action='store_true')
    a=parser.parse_args()
    assert 0<=a.part<a.parts
    check_pi()
    for kind in (2,4):
        rings(kind)
    extra=(a.log/'小边数.txt').read_text().splitlines()
    extra=iter(extra)
    tag=next(extra,None)
    cuts=iter((a.log/'下界.txt').read_text().splitlines())
    for num,(kind,mode,cell,s) in enumerate(large(a.log/'大边数.txt'),1):
        enabled=(num-1)%a.parts==a.part
        serial,n=map(int,next(cuts).split())
        assert serial==num and 31<=n<=401
        if enabled:
            assert check_recipe(kind,mode,cell,s,n), (num,n,cell,s)
            stats['base']+=1
        if a.large_only:
            continue
        for sides in range(31,n):
            if gcd(30,sides)!=1:
                continue
            for j in range(up(sides*cell[0],TURN),sides*cell[1]//TURN+1):
                if gcd(j,sides)!=1:
                    continue
                for e in (0,1):
                    if tag==f'{num} {kind} {sides} {j} {e}':
                        if enabled:
                            stats['extra']+=1
                        for b,t in split(extra,cell,True):
                            if enabled:
                                assert check_recipe(kind,mode,b,t,sides,(j,e)), (num,sides,j,e,b,t)
                                stats['patched']+=1
                        tag=next(extra,None)
                    elif enabled:
                        # The original leaf may also work for the exact angle
                        # without selecting the nearest vertex of this parity.
                        a0=j*TURN//sides
                        sub=(a0,a0+1,*cell[2:])
                        assert (check_recipe(kind,mode,sub,s,sides) or
                                check_recipe(kind,mode,cell,s,sides,(j,e))), (num,sides,j,e,cell,s)
                        stats['direct']+=1
    assert next(cuts,None) is None
    if not a.large_only:
        assert tag is None
    print(a.part,a.parts,*[f'{k}={stats[k]}' for k in ['base','direct','extra','patched']])


if __name__=='__main__':
    main()
