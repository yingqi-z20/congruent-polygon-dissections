"""用有理区间验证有限个严格余量障碍。"""
from functools import lru_cache
from verify import F, sin, cos


@lru_cache(None)
def C(angle):
    angle %= 360
    if angle > 180:
        return C(360-angle)
    if angle > 90:
        return -C(180-angle)
    return cos(angle)


def S(angle):
    return C(90-angle)


def check(n, b, inner, outer, lo, hi, a, h):
    A, H = F(180*a, b), F(180*h, n)
    assert A+H < 180
    r = S(H)/S(A+H)
    s = S(A)/S(A+H)
    assert hi*r < inner
    assert lo*s > outer
    for j in range(b):
        theta = A-F(360*j, b)
        norm2 = 1+r*r-2*r*C(theta)
        normals = [F(180*(2*k+1), n) for k in range(n)]
        values = [C(u)-r*C(theta-u) for u in normals]
        if j in (0,a):
            assert lo*lo*norm2 > outer*outer
            assert all(hi*v < C(F(180,n)) for v in values)
        else:
            assert hi*hi*norm2 < inner*inner or any(lo*v > C(F(180,n)) for v in values)
    distances2 = [1+s*s-2*s*C(H-F(360*l,n)) for l in range(n)]
    assert sum(hi*hi*z < inner*inner for z in distances2) >= 3
    print(f'b={b}, t in [{float(lo)}, {float(hi)}], (a,h)=({a},{h}) verified')


if __name__ == '__main__':
    for l,r,a,h in [('.72822','.78',6,4),('.78','.835',7,3),('.835','.975',6,3)]:
        check(14,16,F('.717'),F('.719'),F(l),F(r),a,h)
    for l,r,a,h in [('.594','.72',4,3),('.72','.78',4,2),('.78','.907',3,3),('.907','.975',2,2)]:
        check(14,8,F('.590'),F('.594'),F(l),F(r),a,h)
