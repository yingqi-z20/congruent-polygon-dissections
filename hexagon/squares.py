#!/usr/bin/env python3
"""Regular hexagon into t*s^2 congruent simply connected polygons.
All validation uses integer arithmetic. Only drawing uses floating point.
"""
from collections import Counter, defaultdict
from itertools import permutations
from math import sqrt
from pathlib import Path
import argparse

# Each pair denotes the centroid of a unit lattice triangle, multiplied by 3.
P = ((1, 1), (1, 4), (2, -1), (2, 2), (2, 5), (4, -2))
Q = ((1, 1), (1, 4), (2, -1), (2, 2), (4, -2), (4, 1))
PERMS = tuple(permutations(range(3)))

# (2*lexicographic index of permutation + negative-sign bit, lattice shift x,y)
BASE = {
  2: ((0,-2,0), (1,2,0), (2,-1,2), (3,1,-2)),
  4: ((0,-4,0),(1,4,0),(2,-2,2),(2,1,2),(2,1,-2),(3,1,0),(3,4,-4),
      (3,-1,-2),(6,0,4),(6,-3,4),(6,2,0),(7,-1,2),(7,0,-4),(7,1,-2),
      (10,1,-2),(11,-4,2)),
  7: ((0,3,-6),(0,2,-6),(0,1,-6),(1,-3,6),(1,-1,2),(1,-2,2),(1,-1,6),
      (1,-2,6),(2,0,-3),(2,-1,3),(2,-6,1),(2,-5,0),(2,-4,-1),(2,-7,2),
      (3,7,-2),(3,0,3),(3,4,1),(3,5,0),(3,6,-1),(4,5,-5),(4,1,2),
      (4,5,-7),(4,5,-6),(5,-2,4),(5,-5,5),(5,-1,-2),(5,-5,6),(5,-5,7),
      (6,-6,4),(6,1,1),(6,1,2),(6,-6,3),(7,6,-3),(7,6,-4),(8,3,3),
      (8,0,-1),(8,1,-2),(8,4,-4),(8,2,-3),(9,-3,-3),(10,3,-2),
      (10,2,5),(10,1,5),(10,4,0),(10,-3,2),(11,-1,-5),(11,-4,0),
      (11,-2,-5),(11,3,-2)),
}

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def xyz(p):
    return p[0], p[1], -p[0]-p[1]

def board(n):
    return {(i, j) for i in range(-3*n+1, 3*n) for j in range(-3*n+1, 3*n)
            if abs(i+j)<3*n and i%3 == j%3 != 0}

def apply(tile, motion, rotation=0):
    code, a, b = motion
    i, j, k = PERMS[code//2]
    sign = 1 if code%2 == 0 else -1
    out = []
    for cell in tile:
        u = xyz(cell)
        v = xyz((sign*u[i]+3*a, sign*u[j]+3*b))
        out.append((v[rotation],v[(rotation+1)%3]))
    return tuple(out)

def anchors(n):
    return ((9, -n-3, 1), (3, n+3, -2), (3, n+2, -1))

def body(n, j):
    return ((5, -n-1, j+2), (7, n+2, j-n-2))

def shell(n):
    for rot in range(3):
        for pose in anchors(n):
            yield apply(P,pose,rot)
        for j in range(n):
            for pose in body(n,j):
                yield apply(P,pose,rot)

def direct_tiles(s):
    require(s>0, 'positive side length required')
    if s==1:
        yield tuple(sorted(board(1)))
        return
    base = 4 if s==4 else (0,7,2)[s%3]
    for pose in BASE.get(base, ()):
        yield apply(Q if base==4 else P, pose)
    for n in range(base, s, 3):
        yield from shell(n)

def narrow(t):
    # Scale P by t. Cut each horizontal unit of width into a separate piece.
    require(t >= 1, 'positive factor required')
    upper = [(e, 3*j+e) for e in (1,2) for j in range(2*t)]
    lower = [(3-e-y, y) for e in (1,2) for j in range(-t,0) for y in [3*j+e]]
    return tuple(upper+lower)

def tiles(s,t=1):
    require(s>0 and t>0, 'positive parameters required')
    if t==1:
        yield from direct_tiles(s)
        return
    require(s>1, 'the subdivision uses s >= 2')
    if s==4:
        s,t=2,4*t
    base=(0,7,2)[s%3]
    strip=narrow(t)
    def split(pose,rot=0):
        code,a,b=pose
        for j in range(t):
            yield apply(((x+3*j,y) for x,y in strip),(code,a*t,b*t),rot)
    for pose in BASE.get(base,()):
        yield from split(pose)
    for n in range(base,s,3):
        for rot in range(3):
            for pose in anchors(n):
                yield from split(pose,rot)
            for j in range(n):
                for pose in body(n,j):
                    yield from split(pose,rot)

def scale(s,t):
    return 2*s*t if s==4 and t>1 else s*t

def check_cover(t, region, label):
    ctr=Counter(p for piece in t for p in piece)
    require(ctr==Counter(region), f'{label} has missing cells, excess cells or overlaps')

def check_symbolic_shell():
    # Each row has n+c entries. For the positive sector the index j runs
    # along -z. For the negative sector it runs along y.
    ds = (1,2,4,5,7,8)
    short = dict(zip(ds, (0,1,1,2,2,3)))
    skip = {-1: dict(zip(ds, (0,1,1,1,1,1))), 1: dict(zip(ds, (0,0,0,0,0,1)))}
    def row(sign,d,n,j):
        a = 3*n+d
        b = (-d)%3 + 3*j
        return (-a,b) if sign<0 else (a,b-a)
    for sign in (-1,1):
        for d in ds:
            require(short[d]==1+(d-2*((-d)%3))//3, 'row length')
    # These are identities between affine functions. Compare coefficients
    # by evaluating at 0,1 in n or at (0,0),(1,0),(0,1) in n,j.
    for sign,idx in ((-1,0),(1,1)):
        arms = [apply(P,body(n,j)[idx]) for n,j in ((0,0),(1,0),(0,1))]
        expected = {tuple(row(sign,d,n,j+skip[sign][d])
                          for n,j in ((0,0),(1,0),(0,1))) for d in ds}
        require(Counter(zip(*arms))==Counter(expected), 'moving cell identity')
    edge = []
    for rot in range(3):
        for idx in range(3):
            edge.extend(zip(*(apply(P,anchors(n)[idx],rot) for n in (0,1))))
    fixed = []
    for rot in range(3):
        for sign in (-1,1):
            for d in ds:
                for j in range(short[d]):
                    pair=[]
                    for n in (0,1):
                        u=xyz(row(sign,d,n,j+(n if j>=skip[sign][d] else 0)))
                        pair.append((u[rot],u[(rot+1)%3]))
                    fixed.append(tuple(pair))
    require(len(set(fixed))==54 and Counter(edge)==Counter(fixed), 'corner cell identity')

def vertices(p):
    i,j=p
    require(i%3==j%3!=0, 'not a unit triangle')
    x,y=i//3,j//3
    if i%3==1:
        return ((x,y),(x+1,y),(x,y+1))
    return ((x+1,y+1),(x,y+1),(x+1,y))

def outline(tile):
    boundary=set()
    for cell in tile:
        tri=vertices(cell)
        for a,b in zip(tri,tri[1:]+tri[:1]):
            if (b,a) in boundary:
                boundary.remove((b,a))
            else:
                boundary.add((a,b))
    nxt=dict(boundary)
    require(len(nxt)==len(boundary), 'pinch point on outline')
    path=[min(nxt)]
    while len(path)<len(boundary):
        path.append(nxt[path[-1]])
    require(nxt[path[-1]]==path[0] and len(set(path))==len(path), 'outline not a simple cycle')
    return path

def verify(s,t=1):
    a=list(tiles(s,t))
    require(len(a)==s*s*t, 'number of pieces')
    check_cover(a,board(scale(s,t)),f'H_{s} factor {t}')
    for piece in a:
        outline(piece)
    return a

def render(pieces,s,out):
    # Neighbouring pieces get different colours. This does not enter the proof.
    paths=list(map(outline,pieces))
    neighbours=defaultdict(set)
    owner={}
    for i,path in enumerate(paths):
        for p,q in zip(path,path[1:]+path[:1]):
            if (q,p) in owner:
                k=owner[q,p]
                neighbours[i].add(k)
                neighbours[k].add(i)
            owner[p,q]=i
    palette=['#16796e','#e8b449','#7695cc','#ca6642','#655490','#95bd66','#bc638e']
    cols={}
    for i in sorted(range(len(pieces)),key=lambda i:-len(neighbours[i])):
        taken={cols[j] for j in neighbours[i] if j in cols}
        cols[i]=next(c for c in palette if c not in taken)
    def pt(x,y):
        return f'{500+(x+y/2)*485/s:.4f},{434-y*sqrt(3)*242.5/s:.4f}'
    res=['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="868" viewBox="0 0 1000 868">',
         f'<title>H_{s} · {len(pieces)} congruent pieces</title>',
         f'<g stroke="#15344a" stroke-linejoin="round" stroke-width="{min(2.1,18/s):.3f}">']
    for i,path in enumerate(paths):
        seq=' '.join(pt(x,y) for x,y in path)
        res.append(f'<polygon points="{seq}" fill="{cols[i]}"><title>{i+1}</title></polygon>')
    res.extend(['</g>','</svg>'])
    Path(out).write_text('\n'.join(res)+'\n',encoding='utf-8')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sides',type=int,nargs='*',default=[1,2,3,4,5,7,11,13,17,19,23,29])
    parser.add_argument('--svg',action='store_true')
    parser.add_argument('--factor',type=int,default=1)
    args=parser.parse_args()
    check_symbolic_shell()
    print('OK • all affine shell identities')
    for n in range(11):
        check_cover(shell(n),board(n+3)-board(n),f'ring {n}')
    if args.factor==1:
        for s,t in ((2,3),(3,2),(4,3),(5,5),(7,2),(11,3)):
            verify(s,t)
            print(f'OK • {s}² × {t} = {s*s*t} congruent tiles')
    t=args.factor
    for s in args.sides:
        shapes=verify(s,t)
        side=scale(s,t)
        print(f'OK • H_{side}: {s*s*t} tiles, {6*side*side} unit triangles')
        if args.svg:
            name=f'H{s}.svg' if t==1 else f'H{s}x{t}.svg'
            render(shapes,side,name)
