"""Integer checks for all the paths used in the 24-to-20 proof."""
from pathlib import Path
from field24 import *

SWAP = [0,9,13,4,8,17]
MOVE = [0,9,11,23,21,18,6,12,16,1]
R = 32  # Coordinates of all triangle vertices have been multiplied by R.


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


def follow(path):
    """Start in target layer 0. Yield (is_source, layer, cumulative displacement)."""
    g = 0
    z = ZERO
    for j,e in enumerate(path):
        assert 0<=e<24
        if j%2 == 0:
            assert e%2 == g
            g,z = e%3,sub(z,U[e])
            yield True,g,z
        else:
            assert e%3 == g
            g,z = e%2,add(z,U[e])
            yield False,g,z


def check_centre():
    for path, expected in ((SWAP,ZERO),(MOVE,(-2,-1,0,2,1,2,-2,-2))):
        for source,g,z in follow(path):
            def lt(r):
                return less(norm2(z), r*r, 10**6)
            def gt(r):
                return less(neg(norm2(z)), -r*r, 10**6)
            if source:
                assert gt(733+130) and lt(1465-130)
            else:
                assert lt(707-130) or (gt(1518+130) and lt(2065-130))
        assert not source and g==1 and z==expected
    gamma = sub(ONE,U[3])
    assert product(gamma,(-2,1,0,0,2,0,-2,0)) == z
    assert product(z,(-8,-8,-8,-7,2,4,6,7)) == gamma
    assert lt(27) and gt(0)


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
            assert inside(t,130)
            return
        for source,g,z in follow(path):
            q = tuple(add(x,scale(z,R)) for x in t)
            if source:
                assert outside(q,733) and inside(q,1465)
            else:
                assert inside(q,707) or (outside(q,1518) and inside(q,2065))
        assert not source and inside(q,707)
        assert all(less(sub(norm2(y),norm2(x)), -R*R,5000) for x,y in zip(t,q))
    visit('T',(ZERO,scale(ONE,24),scale(U[2],24)))
    assert not rows


def check_angles():
    # cos(22.5 degrees) > 92387/100000
    a = 4*92387**2-2*100000**2
    assert 0<a and a*a<2*100000**4
    for r in (707,1518):
        assert 100*(10**6+r*r)-2*r*92387 < 100*707**2
    # 3/4*cos(15 degrees) > 707/1000
    assert sign(sub(scale(U[1],750),scale(ONE,707)))>0


if __name__=='__main__':
    check_parameters()
    check_angles()
    check_descent()
    check_centre()
    print('nearest directions, descent, layer swap, and lattice step OK')
