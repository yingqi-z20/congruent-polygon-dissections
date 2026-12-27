"""仅核验两项待解候选的面积、局部字和下降，不检验严格实流。"""
from math import isqrt
from thirty16.verify import (SCALE, ONE, ZERO, W, UNIT_COORD, DIRECTIONS, Q,
                    add, sub, mul, rot, bar, sign, raw, product, norm2, G, turn, half, cosine)
# 物理坐标近似的单位为 10^-6。精确坐标仍采用 verify.py 的缩放。
M = 10**6
STEP = 25000
ERROR = 18000
CORE = 100000


def floor_real(x, scale):
    """向下取整 Re(x)/scale，先估计再作精确比较。"""
    k = raw(x) // (2*Q**3*scale)
    while sign(sub(x, mul(scale*k, ONE))) < 0:
        k -= 1
    while sign(sub(x, mul(scale*(k+1), ONE))) >= 0:
        k += 1
    assert sign(sub(x, mul(scale*k, ONE))) >= 0
    assert sign(sub(x, mul(scale*(k+1), ONE))) < 0
    return k


def approximate(p):
    x = floor_real(mul(M, p), SCALE)
    d = sub(rot(-1, p), rot(1, p))
    t = sub(p, bar(p))
    y2 = floor_real(mul(-M*M, product(t, t)), 4*SCALE*SCALE)
    y = sign(d) * isqrt(y2)
    return x, y


COORD = list(map(approximate, DIRECTIONS))


def floor_length(p):
    """长度乘百万后向下取整。"""
    return isqrt(floor_real(mul(M*M, norm2(p)), SCALE*SCALE))


delta = sub(sub(UNIT_COORD, turn(1, UNIT_COORD)), sub(turn(1, UNIT_COORD), turn(2, UNIT_COORD)))
assert floor_length(delta) == 43704


def poly(*c):
    h = ZERO
    for x in reversed(c):
        h = add(product(h, G), mul(x, UNIT_COORD))
    return h


def word(seq, start, end, displacement):
    a, p, x, y = start, ZERO, 0, 0
    for k in seq:
        a, dx, dy, _ = next(e for e in GRAPH[a] if e[-1] == k)
        p = add(p, mul(1 if k > 0 else -1, DIRECTIONS[DIR[abs(k)-1]]))
        x, y = x + dx, y + dy
        assert safe(x, y, a, CORE + 2*len(seq))
    assert a == end and p == displacement


def zone(r2, q, e):
    return ((not q or (OUTER[q-1] + e)**2 < r2)
            and r2 < (INNER[q] - e)**2)


def safe(x, y, layer, e):
    r2 = x*x + y*y
    return any(zone(r2, q, e) for q in (RINGS if (layer < 10) == first else OTHER))


def descend(x, y, a, depth, limit):
    for b, dx, dy, k in GRAPH[a]:
        u, v = x + dx, y + dy
        if not safe(u, v, b, ERROR):
            continue
        for c, du, dv, j in GRAPH[b]:
            s, t = u + du, v + dv
            success = s*s + t*t < limit
            if not success and depth == 2:
                continue
            if safe(s, t, c, ERROR) and (success or descend(s, t, c, depth - 2, limit)):
                return True
    return False


def check():
    assert STEP*STEP < 2*(ERROR-12)**2
    for q in RINGS:
        count = [0, 0, 0]
        for x in range(0, OUTER[q]+STEP+1, STEP):
            for y in range(0, OUTER[q]+STEP+1, STEP):
                r2 = x*x + y*y
                if r2 < ((INNER[q-1] if q else CORE)-ERROR)**2:
                    continue
                if r2 > (OUTER[q]+ERROR)**2:
                    continue
                limit = (isqrt(r2) - 2*ERROR - 1)**2
                for depth in (2, 4, 6):
                    if descend(x, y, START, depth, limit):
                        count[depth//2-1] += 1
                        break
                else:
                    raise AssertionError((q, x, y))
        print("圈号", q, "2、4、6 步下降的格心数", count)



# 第一例在除以 V 的坐标中工作，第二例使用原坐标。
for first in (True, False):
    if first:
        A = half(poly(-2,-6,0,2))
        B = half(poly(-3,9,3,-3))
        C = half(poly(-3,6,3,-2))
        D = mul(4,poly(-3,0,1))
        K = half(product(G, D))
        assert mul(64, add(norm2(A),sub(norm2(C),norm2(B)))) == mul(3,product(norm2(D), product(G,add(G,mul(2,ONE)))))
        print("正十五边形十六份候选")
        RADII = (A,B,C,K)
        START, MOD, RINGS, OTHER = 0, 6, (0,2), (1,3)
    else:
        d = mul(2,sub(cosine(1),cosine(3)))
        B,C,K = half(mul(5,d)),mul(4,d),half(mul(13,d))
        assert mul(13,sub(norm2(C),norm2(B))) == mul(3,norm2(K))
        print("正三十边形二十六份候选")
        RADII = (B,C,K)
        START, MOD, RINGS, OTHER = 10, 3, (0,2), (1,)
    INNER = [floor_length(t) for t in RADII]
    OUTER = [floor_length(product(t,W))+1 for t in RADII]
    assert all(sign(h)>0 for h in RADII)
    assert all(x<y for x,y in zip(OUTER,INNER[1:]))
    GRAPH = [[] for _ in range(10+MOD)]
    DIR = [(j-2*(j//30)+(not first))%30 for j in range(60)]
    for j in range(60):
        a,b = j%5+5*(j//30),10+j%MOD
        x,y = COORD[DIR[j]]
        GRAPH[a].append((b,x,y,j+1))
        GRAPH[b].append((a,-x,-y,-j-1))
    if first:
        word((6,-54,49,-1,11,-41,31,-43,38,-20,5,-35,55,-37,32,-2),0,1,ZERO)
        word((21,-51,56,-26,1,-31),0,5,ZERO)
        word((1,-31,36,-6,21,-57,52,-34,54,-18,3,-21),0,0,delta)
    else:
        word((-25,15,-42,32),10,11,ZERO)
        word((-43,53,-26,21,-54,59,-20,10,-58,43,-10,25),10,10,delta)
    check()
