"""Integer checks for all the paths used in the 30-to-25 proof."""
from pathlib import Path
from field30 import *

SWAP = [0,18,14,23,21,18,20,17,19,1]
MOVE = [0,12,14,29,9,24,26,8]
R = 80  # All test vertices multiplied by 80.

def less(x, a, b=1):
    """The real field element x must be strictly less than a/b."""
    return sign(sub(scale(ONE,a), scale(x,b))) > 0


def inside(t, r):
    return all(less(norm2(x),(r*R)**2,10**6) for x in t)


def outside(t, r):
    # All three vertices lie in a common half-plane outside the indicated disk.
    w = add(t[0],add(t[1],t[2]))
    s = scale(norm2(w),4*(r*R)**2)
    for x in t:
        v = dot2(x,w)
        if sign(v)<=0 or sign(sub(scale(product(v,v),10**6),s))<=0:
            return False
    return True


def follow(path, from_source=False):
    """Start in layer 0. Yield (is_source, layer, cumulative displacement)."""
    g = 0
    z = ZERO
    for j,e in enumerate(path):
        assert 0<=e<30
        if (j%2 == 0) != from_source:
            assert e%2 == g
            g,z = e%3,sub(z,U[e])
            yield True,g,z
        else:
            assert e%3 == g
            g,z = e%2,add(z,U[e])
            yield False,g,z


def check_centre():
    for path, target_layer, expected in (
            (SWAP,1,(-1,2,0,-2,1,0,0,0)), (MOVE,0,(-6,-2,3,5,3,1,-3,-4))):
        for source,g,z in follow(path):
            def lt(r):
                return less(norm2(z),r*r,10**6)
            def gt(r):
                return less(neg(norm2(z)),-r*r,10**6)
            if source:
                assert gt(673+150) and lt(1547-150)
            else:
                assert lt(661-150) or (gt(1574+150) and lt(2223-150))
        assert not source and g==target_layer and z==expected
        assert lt(19 if target_layer else 12)
    assert product(z,(-2,-8,-16,-21,-21,-16,-8,-2)) == ONE


def midpoint(a,b):
    p = add(a,b)
    assert all(t%2==0 for t in p)
    return tuple(t//2 for t in p)


def check_descent():
    rows = {}
    for line in (Path(__file__).resolve().parent/'descent.txt').read_text().splitlines():
        key,*edges = line.split()
        assert key not in rows and len(key)<=4
        rows[key] = list(map(int,edges))
    def visit(name,t):
        if name not in rows:
            assert len(name)<4
            a,b,c = t
            d,e,f = midpoint(a,b),midpoint(b,c),midpoint(c,a)
            for j,q in enumerate(((a,d,f),(b,e,d),(c,f,e),(d,e,f))):
                visit(name+str(j),q)
            return
        path = rows.pop(name)
        if not path:
            assert inside(t,100)
            return
        for source,g,z in follow(path,name[0]!="T"):
            q = tuple(add(x,scale(z,R)) for x in t)
            if source:
                assert outside(q,673) and inside(q,1547)
            else:
                assert inside(q,661) or (outside(q,1574) and inside(q,2223))
        assert not source and inside(q,661)
        assert all(less(sub(norm2(y),norm2(x)), -R*R,5000) for x,y in zip(t,q))
    visit('T',(ZERO,scale(ONE,56),scale(U[2],56)))
    for j in range(3):
        a,b,c,d = scale(U[j],120),scale(U[j],128),scale(U[j+1],128),scale(U[j+1],120)
        visit(chr(65+2*j),(a,b,c))
        visit(chr(66+2*j),(a,c,d))
    assert not rows


def check_angles():
    # cos(18 degrees) > .951
    assert sign(sub(scale(add(ONE,U[3]),10**6),scale(ONE,2*951**2)))>0
    for r in (661,1530):
        assert 10**6+r*r-2*r*951 < 661**2
    assert sign(sub(scale(U[1],700),scale(ONE,661)))>0
    # 1.6*cos(6 degrees) > 1.574
    assert sign(sub(scale(N,1600**2),scale(ONE,2*1574**2)))>0


if __name__=='__main__':
    check_parameters()
    check_angles()
    check_descent()
    check_centre()
    print('nearest directions, descent, layer swap, and lattice step OK')
