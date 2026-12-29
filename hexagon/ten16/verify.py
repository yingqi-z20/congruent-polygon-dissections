"""正十边形十六等分的精确流量检验。仅需 Python 3.10 以上标准库。"""
from pathlib import Path
import lzma
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from cycleflow import (Model, scaled, turn, sub, add, bar, real2, sign, meet,
                       record, times_g)
from packedflow import Cells, before_sum
from centerroutes import product, square, G, ONE


class Decagon(Model):
    """坐标整体乘 scale。radii 存放加倍的内切圆半径。"""

    def __init__(self, scale, den):
        assert scale > 0 and den > 0
        self.scale, self.den = scale, den
        self.unit = self.shift = (scale,) + (0,)*7
        a = (-3, -17, 0, 5)
        b = (4, 13, -1, -3)
        c = (1, 0, 1, 0)
        d = (0, -3, 0, 1)
        k = scaled(4, sub(times_g(d), d))
        assert k == (-4, 28, 4, -8)
        assert sign(d) > 0
        assert add(square(a), sub(square(c), square(b))) == \
            scaled(2, product(sub(square(G), ONE), square(d)))
        self.radii = [scaled(scale, z) for z in (a, b, c, k)]
        self.planes = [[(i, h) for i in range(0, 30, 3 if j == 3 else 1)]
                       for j, h in enumerate(self.radii)]
        for j, h in enumerate(self.radii):
            assert sign(h) > 0
            if j:
                u = self.radii[j-1]
                v = meet(0, u, 1, u)
                assert all(sign(sub(h, real2(turn(-i, v)))) > 0 for i in range(30))
        self.X = [(1, 0), (-1, 1), (1, 2)]
        self.Y = [(1, 3), (-1, 2), (1, 1), (-1, 0)]


def verify():
    with lzma.open(HERE/"mesh.txt.xz", "rt", encoding="ascii") as stream:
        cells = Cells(stream, 0, Decagon)
    assert not cells.bad and min(cells.w[1:]) > 0
    model = cells.model
    print("分母", model.den, "分子种数", len(cells.w)-1, "分子范围",
          min(cells.w[1:]), max(cells.w), flush=True)
    source, mask, subtotal, target = {}, {}, {}, {}
    for p, d, row in cells.flags():
        if row[0]:
            for i in range(0, 30, 5):
                record(source, 2*i+d, turn(i, p), row[0])
                record(source, 2*i-d, turn(i, bar(p)), -row[0])
        for h in range(6):
            marked, w = row[1+h], row[7+h]
            if not (marked or w):
                continue
            t, z = d-10*h, turn(-5*h, p)
            record(mask, t, z, marked)
            record(mask, -t, bar(z), -marked)
            if w:
                # f 在实轴反射下不变。对目标旋转求和时，连镜像室一起计入。
                before_sum(subtotal, t, add(z, model.shift), w)
    print("轨道归并后剩余目标记录", len(subtotal), flush=True)
    for (d, p), w in subtotal.items():
        for j in range(0, 30, 3):
            record(target, 2*j+d, turn(j, p), w)
            record(target, 2*j-d, turn(j, bar(p)), -w)
    model.check_domains(source, mask, target)
    print("严格正流与全部几何等式均已验证。")


if __name__ == "__main__":
    verify()
