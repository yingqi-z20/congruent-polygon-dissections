"""Independent proof of 23-gon and 29-gon parameter boxes. Python integers only."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path

src = Path(__file__).resolve().parents[2] / "复核记录/二十三边形/格点样例.txt"
B, H, N = 1 << 60, 1 << 23, 23
mid = -75040, 245736, -425568, 8388368
rad = 32, 24, 32, 16

def check(test):
    if not test:
        raise RuntimeError("bad certificate")

def atan_inv(n):
    terms = [Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(19)]
    return sum(terms[:-1]),sum(terms)

a,b = atan_inv(5)
c,d = atan_inv(239)
pi = Q(314159265358979323846,10**20)
check(pi < 16*a-4*d < 16*b-4*c < pi + Q(1,10**20))

@lru_cache(None)
def cosine(angle):
    """Nearest cosine * B with error less than 2 units."""
    t = angle%2
    if t > 1:
        t = 2-t
    if 2*t > 1:
        return -cosine(1-t)
    q = -(pi*t)**2
    total = term = Q(1)
    for i in range(1,15):
        term *= q/(2*i*(2*i-1))
        total += term
    check(abs(term*q)/(30*29) < Q(1,B))
    return round(total*B)

def terms(path,j,seed):
    # A term (k,b,r,d) denotes omega^k u^b (r+i im) / H, with
    # independent component errors bounded by the two entries of d.
    items = [(0,0,(seed[0]-mid[0],seed[1]),(rad[0],0))]
    for index in path:
        eps = 1 if index%6 < 3 else -1
        sign = 1 if index < 6 else -1
        disp = (-index%3,0,(sign*mid[1],sign*eps*mid[2]),rad[1:3])
        if index >= 6:
            items.append(disp)
        items = [(k,b+sign*eps,r,d) for k,b,r,d in items]
        if index < 6:
            items.append(disp)
    yield 0,0,(mid[0],0),(rad[0],0)
    for k,b,r,d in items:
        yield k+j,b,r,d

def plane(items,side,need,v,half):
    # Re(z exp(-i pi(2 side+1)/N)) - cos(pi/N).
    alpha = Q(2*side+1,N)
    base = -H*cosine(Q(1,N))
    err = 2*H
    c_slope = 0
    for idx,(k,b,r,d) in enumerate(items):
        ang = Q(2*k,3)+b*v/(3*H)-alpha
        cs = cosine(ang),cosine(ang+Q(1,2))
        # |cos(x)-cos(y)| <= |x-y| and pi/3 < 1.05
        diff = 2 - (-105*abs(b)*B*half//(100*H))
        # The first two real parts contain the same variable +c and -c.
        # Keep its coefficient until after addition.
        if idx < 2:
            c_slope += cs[0] if idx == 0 else -cs[0]
        for axis,(val,radius,t) in enumerate(zip(r,d,cs)):
            base += val*t
            if idx >= 2 or axis:
                err += radius*abs(t)
            err += diff*(abs(val)+radius)
    err += rad[0]*abs(c_slope)
    return (-base if need else base) > err

def prove(items,side,need,v,half,depth=0):
    if plane(items,side,need,v,half):
        return depth
    check(depth<12)
    return max(prove(items,side,need,v+s*half/2,half/2,depth+1) for s in (1,-1))

def patterns():
    # (polygon membership at the three sites, values on twelve outgoing edges).
    for i,j in product(range(3),repeat=2):
        yield (1,)*3, tuple(int(k in (i,3+j)) for k in range(12))
    for ways in product(range(3),repeat=3):
        yield tuple(int(x>0) for x in ways), (0,)*6 + tuple(
            int(x==choice) for choice in (1,2) for x in ways)

def verify(lines=None):
    if lines is None:
        lines = src.read_text().splitlines()
    x,y,count = map(int,lines[0].split())
    check(len(lines)==count+1 and max(abs(x),abs(y))<=H)
    nodes = {():[]}
    planes = depth = 0
    for line in lines[1:]:
        code,j,need,l = line.split()
        path = () if code=='0' else tuple(int(t,16)-1 for t in code)
        j,need,l = int(j),int(need),int(l)
        check(0<=j<3 and need in (0,1) and 0<=l<N)
        check(all(0<=k<12 for k in path))
        check(all((b-a)%12!=6 for a,b in zip(path,path[1:])))
        for i in range(1,len(path)+1):
            nodes.setdefault(path[:i],[])
        nodes[path].append((j,need))
        items = list(terms(path,j,(x,y)))
        for side in range(N) if need else [l]:
            planes += 1
            depth = max(depth,prove(items,side,need,Q(mid[3]),Q(rad[3])))
    options = {}
    for path in sorted(nodes, key=len, reverse=True):
        possible = set()
        for membership,edges in patterns():
            if all(membership[j]==v for j,v in nodes[path]) and all(
                value in options.get(path+(k,),(0,1)) for k,value in enumerate(edges)):
                possible.add(edges[(path[-1]+6)%12] if path else 1)
        options[path] = possible
    check(not options[()])
    print("verified", N, mid, rad, "observations",count,"planes",planes,
          "bisections depth",depth,"tree nodes",len(options),"tree depth",max(map(len,nodes)))

if __name__=="__main__":
    import sys
    if sys.argv[1:] == ["29"]:
        N = 29
        mid = 46056, -338442, -799752, 1048580
        rad = 8, 6, 8, 4
        src = src.parents[1] / "二十九边形/母边样例.txt"
    elif sys.argv[1:] == ["29","19"]:
        N = 29
        mid = 46152, -377862, -909320, 1253180
        rad = 8, 6, 8, 4
        src = src.parents[1] / "二十九边形/母边收紧.txt"
    elif sys.argv[1:] == ["29","20"]:
        N = 29
        mid = 46152, -371718, -910744, 1310724
        rad = 8, 6, 8, 4
        data = (src.parents[1]/"二十九边形/母边复验.txt").read_text().splitlines()
        check(len(data)==15)
        for start in (0,5,10):
            verify(data[start:start+5])
        sys.exit(0)
    elif sys.argv[1:] == ["29","extra"]:
        N = 29
        data = (src.parents[1]/"二十九边形/补充清单.txt").read_text().splitlines()
        centers = set()
        while data:
            dims = tuple(map(int, data[0].split()))
            check(len(dims)==8 and min(dims[4:])>0 and dims not in centers)
            centers.add(dims)
            mid, rad = dims[:4], dims[4:]
            end = 2+int(data[1].split()[-1])
            check(2<end<=len(data))
            verify(data[1:end])
            data = data[end:]
        check(centers)
        sys.exit(0)
    elif sys.argv[1:] == ["29","crop"]:
        N = 29
        rad = 4, 3, 4, 2
        data = (src.parents[1]/"二十九边形/裁剪七盒.txt").read_text().splitlines()
        centers = set()
        while data:
            mid = tuple(map(int, data[0].split()))
            check(len(mid)==4 and mid not in centers)
            centers.add(mid)
            end = 2+int(data[1].split()[-1])
            check(2<end<=len(data))
            verify(data[1:end])
            data = data[end:]
        check(len(centers)==7)
        sys.exit(0)
    elif sys.argv[1:]:
        raise ValueError(sys.argv[1:])
    verify()
