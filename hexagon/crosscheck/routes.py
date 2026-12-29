"""三题路径的另一次检查。仅依赖 angles.py 和 Python 标准库。"""
from fractions import Fraction as F
from math import isqrt
from collections import Counter
from angles import constants

if not __debug__:
    raise RuntimeError("请启用断言")

SINE = constants()
UNIT = 10**7
HALF_BOX = UNIT // 100
MARGIN = UNIT * 142 // 10000
CORE = UNIT // 10


def sin6(j):
    k = j % 30
    v = SINE[min(k, 30-k)]
    return F(-v if j % 60 >= 30 else v, SINE[15])


def reduce30(coeff):
    """按 Phi_30 作整系数长除。"""
    t = list(coeff) + [0]*8
    poly = (1, 1, 0, -1, -1, -1, 0, 1, 1)
    for j in reversed(range(8, len(t))):
        a = t[j]
        for k, c in enumerate(poly):
            t[j-8+k] -= c*a
    return tuple(t[:8])


def check(n):
    first = n == 15
    step = 6 if first else 3
    origin = 0 if n in (10, 15) else 10
    core = 17*UNIT//100 if n == 10 else CORE
    g = 2*sin6(17)
    # h are apothems. All errors from replacing trigonometric values in
    # the formulas below are less than 10^-18, by the triangle inequality.
    if n == 10:
        D = 2*sin6(21)
        radii = ((-3-17*g+5*g**3)/2, (4+13*g-g*g-3*g**3)/2,
                 (1+g*g)/2, 2*(g-1)*D)
        circum = [h/sin6(16) for h in radii[:3]] + [radii[3]/sin6(18)]
        # Directly square the Laurent polynomials in V and reduce modulo Phi_30.
        def times(*polys):
            seq = [1]+[0]*29
            for y in polys:
                seq = [sum(b*seq[(j-i) % 30] for i,b in enumerate(y)) for j in range(30)]
            return seq

        a, b, c, d = [0]*30, [0]*30, [0]*30, [0]*30
        a[0], b[0], c[0] = -3, 2, 3
        for s in (-1, 1):
            a[s], a[3*s] = -2, 5
            b[s], b[2*s], b[3*s] = 4, -1, -3
            c[2*s], d[3*s] = 1, 1
        t = [0]*30
        t[0] = t[2] = t[-2] = 2
        assert not any(reduce30([x-y+z-h for x,y,z,h in zip(
            times(a,a), times(b,b), times(c,c), times(t,d,d))]))
    elif first:
        D = 4*(g*g-3)
        radii = (-1-3*g+g**3, (-3+9*g+3*g*g-3*g**3)/2,
                 (-3+6*g+3*g*g-2*g**3)/2, D*g/2)
        circum = [h/sin6(16) for h in radii[:3]] + [D]
    else:
        delta = g - 2*sin6(21)
        radii = (5*delta/2, 4*delta, 13*delta/2)
        circum = [h/sin6(16) for h in radii]
    lower = [int(r*UNIT)-1 for r in radii]
    upper = [int(r*UNIT)+2 for r in circum]
    assert all(a < b for a,b in zip(lower,upper))
    assert all(a < b for a,b in zip(upper,lower[1:]))
    assert 43704 < (2-g)*10**6 - F(1,10**12) < 43705 - F(2,10**12)
    assert abs(sin6(31)) < F(11,100) and sin6(16) > F(99,100)
    assert 43705**2 * 222 < 100 * (2*33000)**2
    assert sin6(23) > F(2,3) and 2*46000*F(2,3)>43705
    assert 46000*100*1000 < 1064*43704*99
    assert 43705*1564 < CORE*100
    assert (MARGIN-12)**2 > 2*HALF_BOX**2

    # For n=15 use the authors' frame rotated through -12 degrees.
    fan = [[] for _ in range(10+step)]
    for k in range(30 if n==10 else 60):
        s, j = divmod(k,30)
        a, b = j%5+5*s, 10+j%step
        i = j if n==10 else (j+1-2*s-int(first)) % 30
        dx = round(UNIT*sin6(2*i+15))
        dy = round(UNIT*sin6(2*i))
        fan[a].append((b,dx,dy,k+1,i))
        fan[b].append((a,-dx,-dy,-k-1,i))

    def inside(layer,x,y,e):
        t = x*x+y*y
        parity = 0 if (layer<10)==(origin==0) else 1
        for j in range(parity,len(radii),2):
            if t < (lower[j]-e)**2 and (j==0 or t>(upper[j-1]+e)**2):
                return True
        return False

    # Positive labels number the edges from 1; negative labels are reverse.
    if n==10:
        words = [(2,False,[11,-23,28,-16,21,-3]),
                 (0,True,[26,-14,9,-30,25,-7,12,-21,1,-19,14,-23,3,-6,1,-4,19,-1])]
    elif first:
        words = [
            (1,False,[6,-54,49,-1,11,-41,31,-43,38,-20,5,-35,55,-37,32,-2]),
            (5,False,[21,-51,56,-26,1,-31]),
            (0,True,[1,-31,36,-6,21,-57,52,-34,54,-18,3,-21])]
    else:
        words = [(11,False,[-25,15,-42,32]),
                 (10,True,[-43,53,-26,21,-54,59,-20,10,-58,43,-10,25])]
    for end, nonzero, word in words:
        ell = origin
        x = y = 0
        coeff = [0]*30
        for j,w in enumerate(word):
            [(ell,dx,dy,_,i)] = [a for a in fan[ell] if a[3]==w]
            coeff[i] += 1 if w>0 else -1
            x += dx
            y += dy
            assert inside(ell,x,y,core+2*(j+1))
        assert ell==end and reduce30(coeff)==reduce30([1,-2,1] if nonzero else [])

    def shortest(x,y):
        # Breadth first, both steps checked separately. A nearest true point
        # differs by at most sqrt(2)/100 and the rounding errors up to depth 6.
        stop = (isqrt(x*x+y*y)-2*MARGIN-10)**2
        frontier = {(origin,x,y)}
        for depth in (2,4,6):
            out = set()
            for u,i,j in frontier:
                for v,dx,dy,_,_ in fan[u]:
                    a,b = i+dx,j+dy
                    if not inside(v,a,b,MARGIN):
                        continue
                    for t,ex,ey,_,_ in fan[v]:
                        r,s = a+ex,b+ey
                        if not inside(t,r,s,MARGIN):
                            continue
                        if r*r+s*s<stop:
                            return depth
                        out.add((t,r,s))
            frontier = out
        raise ValueError((n,x,y))

    print(n,"center words",len(words))
    for q in (0,2):
        a,b = (lower[q-1] if q else core)-MARGIN,upper[q]+MARGIN
        step_size = 2*HALF_BOX
        grid = range(0,b+step_size,step_size)
        counts = Counter(shortest(x,y) for x in grid for y in grid
                         if a*a<=x*x+y*y<=b*b)
        print(n,"ring",q,"total",sum(counts.values()),"depths",sorted(counts.items()))


if __name__=="__main__":
    check(10)
    check(15)
    check(30)
