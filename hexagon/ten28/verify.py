"""正十边形二十八等分。逐项核验坐标、权重和三个指示函数恒等式。"""
from array import array
from pathlib import Path
from collections import Counter
import lzma

from field import (ONE, G, times_g, square, product, scaled, turn, sub, add,
                   bar, real2, sign, meet, boundary, convex, record)

HERE = Path(__file__).resolve().parent


class Decagon:
    """坐标乘 scale。radii 存放两倍内切圆半径。"""

    def __init__(self, scale, den):
        assert scale > 0 and den > 0
        self.scale, self.den = scale, den
        self.unit = (scale,) + (0,)*7
        self.shift = add(turn(1, self.unit), turn(2, self.unit))
        a = (20, 19, -5, -5)
        b = (-13, -23, 5, 7)
        c = (17, 21, -3, -5)
        d = (-3, -7, 1, 2)
        k = scaled(7, times_g(d))
        assert all(not (i % 2) for h in (square(d), sub(a, k), sub(c, b)) for i in h)
        assert sign(d) > 0
        assert add(square(a), sub(square(c), square(b))) == \
            scaled(7, product(square(d), times_g(add(G, scaled(2, ONE)))))
        self.radii = [scaled(scale, z) for z in (a, b, c, k)]
        self.planes = [[(i, h) for i in (range(1, 20, 2) if j == 3 else range(20))]
                       for j, h in enumerate(self.radii)]
        for j, h in enumerate(self.radii):
            assert sign(h) > 0
            if j:
                u = self.radii[j-1]
                v = meet(0, u, 1, u)
                assert all(sign(sub(h, real2(turn(-i, v)))) > 0 for i in range(20))
        self.X = [(1, 0), (-1, 1), (1, 2)]
        self.Y = [(1, 3), (-1, 2), (1, 1), (-1, 0)]

    def check_domains(self, source, mask, target):
        # 源层、合法边号 0 的域、目标层的指示函数。
        for s, i in self.X:
            boundary(source, self.planes[i], -s)
            for t, j in self.Y:
                moved = [(k, sub(h, real2(turn(-k, self.shift)))) for k, h in self.planes[j]]
                boundary(mask, self.planes[i]+moved, -s*t)
        for t, j in self.Y:
            boundary(target, self.planes[j], -self.den*t)
        for name, residues in (("源", source), ("合法域", mask), ("目标", target)):
            print(name, "未抵消记录", len(residues), flush=True)
            assert not residues, next(iter(residues.items()), None)


class Cells:
    """紧凑保存凸室，另用单链表按顶点读出邻接的室。"""

    def __init__(self, f):
        def row():
            return tuple(map(int, f.readline().split()))

        scale, den, nv, nc, nw = row()
        self.model = Decagon(scale, den)
        self.v = array('i')
        for _ in range(nv):
            z = row()
            assert len(z) == 8
            self.v.extend(z)
        self.w = [0]+[int(f.readline()) for _ in range(nw)]
        assert nv > 0 and nc > 0 and nw > 0
        assert all(0 < t < den for t in self.w[1:])
        self.head = array('i', [-1])*nv
        self.link = array('i')
        edge_count = 0
        self.room = array('I')
        self.weights = array('I')
        stats = Counter()
        for i in range(nc):
            v = row()
            n, r = divmod(len(v)-8, 2)
            assert n >= 3 and not r
            wi, ids, ds = v[:8], v[8:8+n], v[8+n:]
            assert all(0 <= k < nv for k in ids)
            assert all(0 <= k <= nw for k in wi)
            convex(tuple(self.point(k) for k in ids), ds)
            amount = count = 0
            for h, key in enumerate(wi):
                if not key:
                    continue
                w = self.w[key]
                amount += w
                count += 1
                assert w > 0
            assert count >= 2 and amount == den
            stats["marked"] += count
            edge_count += n
            self.weights.extend(wi)
            for j, k in enumerate(ids):
                self.link.append(self.head[k])
                self.head[k] = len(self.link)-1
                # 逆时针边界，顶点的入边和出边按无向平行类编码。
                self.room.append(400*i+20*(ds[j-1] % 20)+ds[j] % 20)
            if (i+1) % 500000 == 0:
                print("已核验凸室", i+1, flush=True)
        assert not f.read().strip()
        print("顶点", nv, "凸室", nc, "总边数", edge_count, dict(stats), flush=True)

    def point(self, k):
        return tuple(self.v[8*k:8*k+8])

    def flags(self):
        for k, j in enumerate(self.head):
            buf = {}
            while j >= 0:
                i, tag = divmod(self.room[j], 400)
                before, after = divmod(tag, 20)
                if before not in buf:
                    buf[before] = [0]*17
                if after not in buf:
                    buf[after] = [0]*17
                x, y = buf[before], buf[after]
                x[0] -= 1
                y[0] += 1
                for h, r in enumerate(self.weights[8*i:8*i+8], 1):
                    if r:
                        x[h] -= 1
                        y[h] += 1
                        x[8+h] -= self.w[r]
                        y[8+h] += self.w[r]
                j = self.link[j]
            for d, values in buf.items():
                if any(values):
                    yield self.point(k), d, values
        del self.head, self.link, self.room, self.weights, self.w


def verify():
    with lzma.open(HERE/"mesh.txt.xz", "rt", encoding="ascii") as stream:
        cells = Cells(stream)
    model = cells.model
    print("分母", model.den, "分子种数", len(cells.w)-1, "分子范围",
          min(cells.w[1:]), max(cells.w), flush=True)
    source, mask, subtotal, target = {}, {}, {}, {}
    for p, d, row in cells.flags():
        for h in range(8):
            count, marked, w = row[0], row[1+h], row[9+h]
            if not (count or marked or w):
                continue
            z, t = turn(-5*(h % 4), p), d-10*(h % 4)
            if h >= 4:
                t, z = -t, bar(z)
                count, marked, w = -count, -marked, -w
            record(source, t, z, count)
            record(mask, t, z, marked)
            if w:
                # 在目标二面体轨道中取代表。旋转 V^2 使方向号加 4，
                # 半转不改无向方向号。反射使方向号和有向系数均取负。
                j, r = divmod(t, 4)
                q = turn(-2*j, add(z, model.shift))
                q = min(q, scaled(-1, q))
                other = (-r) % 4
                if other <= r:
                    mirror = bar(q)
                    if r:
                        mirror = turn(2, mirror)
                    mirror = min(mirror, scaled(-1, mirror))
                    if (other, mirror) < (r, q):
                        r, q, w = other, mirror, -w
                record(subtotal, r, q, w)
    print("目标轨道归并后剩余记录", len(subtotal), flush=True)
    for (d, p), w in subtotal.items():
        for j in range(0, 20, 2):
            record(target, 2*j+d, turn(j, p), w)
            record(target, 2*j-d, turn(j, bar(p)), -w)
    model.check_domains(source, mask, target)
    print("严格正流与三条几何恒等式均通过。")


if __name__ == "__main__":
    verify()
