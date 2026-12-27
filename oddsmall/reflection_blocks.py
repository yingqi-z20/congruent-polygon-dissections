"""当 m=6p 时，反射伙伴的二阶 Schur 块。依赖 ../five/blocks.py。"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "five"))
from blocks import Block, eta, norm, order, vs, r, z, e, sp

# 每个系数以 [r 的幂次, eta 的幂次] 表示。反向放置写实际的反射系数。
cases = [
    (0, [[0, 3], [1, 1], [1, -1]]),
    (0, [[0, 1], [0, -1], [1, 3]]),
    (0, [[0, 1], [0, -1], [1, 0]]),
    (0, [[0, 1], [0, 2], [1, 3]]),
    (0, [[0, 1], [0, 2], [1, 0]]),
    (1, [[0, 3], [1, 1], [0, -2]]),
    (1, [[0, 2], [1, 0], [1, -1]]),
    (1, [[1, 1], [1, -1], [1, 0]]),
]


class MirrorBlock(Block):
    def __init__(self, case):
        beta, angles = cases[case]
        self.n = 4-beta
        self.shifts = [(0, 0)]+[(vs[i], vs[i+1]) for i in range(0, 6, 2)]
        self.shifts.insert(self.n, (0, 0))
        self.angles = [[0, 0]]+angles
        self.angles.insert(self.n, [0, 0])
        self.case = case
        self.offset = 3 if case in (1, 2, 3, 4) else 0

    def spectrum(self):
        T=z+1/z
        H=(e-1)*z-e/z
        F=e*z+(1-e)/z
        expect=[
            (7+4*T,0,4-2*T,3),
            (9+3*T,4-2*T,0,1+T),
            (9+3*T,4+2*T,0,1-T),
            (9+3*T,4+2*H,0,1-T),
            (9+3*T,4-2*H,0,1+T),
            (1+2*T,0,4+2*H,-3),
            (3+T,0,2*F,3+3*T),
            (3+T,0,-2*T,3-3*T),
        ][self.case]
        for j in range(4):
            assert not norm(self.det(j).subs(z,z/r**j)-expect[j])

    def left(self, j):
        if self.case in (5, 6, 7):
            return sp.Matrix([[-1, z*r**j]])
        A, B, C, D = self.term(j)
        return sp.Matrix([[-C, A]])

    def right(self, j):
        if self.case == 6:
            return sp.Matrix([[-eta[-j % 6]], [1]])
        if self.case == 7:
            return sp.Matrix([[-1], [1]])
        A, B, C, D = self.term(j)
        return sp.Matrix([[-B], [A]])

    def boundary(self):
        # 两个 p 的奇数倍指标，分别在模 6 下等于 1 与 -1。
        for j in (-1, 1):
            assert self.det(j) == 0
            x, _, y, _ = self.term(j).subs(z,r**(-j))
            assert norm(x) and not norm(x-y)
            for k in (-1, 1):
                p, q = 1 + (k-j)//2, 1 + (j-k)//2
                den, val = 1, self.term(j, p, q)
                for h, l in [(1, 0), (0, 1)]:
                    if h > p or l > q:
                        continue
                    s = j+h-l
                    a = self.term(s, p-h, q-l)*self.term(s).adjugate()*self.term(j, h, l)
                    val = (self.det(s)*val-den*a).applyfunc(norm)
                    den = norm(den*self.det(s))
                yield f"boundary {j} {k}", norm((self.left(k)*val)[0].subs(z,r**(-j)))

    def items(self):
        self.spectrum()
        k0 = self.offset
        for j in (-1, 1):
            assert self.det(j+k0) == 0
            assert self.matvec(self.term(j+k0), self.right(j+k0)) == sp.zeros(2, 1)
            assert self.matvec(self.left(j+k0), self.term(j+k0)) == sp.zeros(1, 2)
        if not k0:
            yield 'area', self.area()
            yield 'length', self.length()
            yield from self.boundary()
        else:
            yield 'area', self.evenmom(0, 2)
            if self.case != 1:
                yield 'one', self.evenmom(1, 1)
            yield 'three', self.evenmom(3, 1)
        for j, k in [(-1, 1), (-1, -1), (1, -1), (1, 1)]:
            yield (j, k), self.block(j+k0, k+k0)
