"""定理 32，m=6p 的八种角度的统一秩证书。"""
from reflection_blocks import MirrorBlock, cases, e, norm, order, r, z, sp, vs
from certificate import mac, determinant, divisible

if not __debug__:
    raise RuntimeError("请启用 Python 断言")

rays = [
    [2, 2/r, 1-e, e/r, e, (1-e)/r],
    [1-e, e/r, e, (1-e)/r, 2, 2/r],
    [1-e, e/r, e, (1-e)/r, 0, 0],
    [1-e, e/r, 2-e, (1+e)/r, 2, 2/r],
    [1-e, e/r, 2-e, (1+e)/r, 0, 0],
    [2, 2/r, 1-e, e/r, 1+e, (2-e)/r],
    [2-e, (1+e)/r, 0, 0, e, (1-e)/r],
    [1-e, e/r, e, (1-e)/r, 0, 0],
]
tangents = {
    2: [0, 1/r, 1, 0, 0, 0],
    4: [0, e, r*(1-e), 1, 0, 0],
    6: [0, 0, 0, 0, r, 1],
    7: [0, 1/r, 1, 0, 0, 0],
}


def equations(i, data):
    for label, expr in data.items():
        lo, hi = order(expr)
        if isinstance(label, tuple):
            width = 2 if i in (0, 5) else 4
            if label[0] == label[1]:
                width += 2
            assert hi-lo <= width
        else:
            assert lo == hi == 0
        for k in range(lo, hi+1):
            f = expr.coeff(z, k)
            if f:
                yield f


def verify(i, data):
    fs = list(equations(i, data))
    D = {a: sp.sympify(b) for a, b in zip(vs, rays[i])}
    for f in fs:
        assert not norm(f.xreplace(D)), (i, f)
        if i in tangents:
            assert not norm(sum(f.diff(x).xreplace(D)*w
                                for x, w in zip(vs, tangents[i]))), (i, f)
    H = mac(fs)
    size = 54 if i in tangents else 55
    F, degree = determinant(H, size)
    bad = list(divisible(F))
    print(i, len(fs), len(H), size, degree, F.degree(), bad, flush=True)
    assert not bad


if __name__ == '__main__':
    for i in range(len(cases)):
        verify(i, dict(MirrorBlock(i).items()))
