"""十边形 16 份与三十边形 26 份的低内存网格检查。只用 Python 标准库，保留断言。"""
from array import array
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import lzma

from cycleflow import (Model, add, sub, scaled, turn, bar, real2, sign,
                       ZERO, convex, record, buckets, floor_value, separates,
                       inside, outside, legal)


class Cells:
    """紧凑保存凸室，另用单链表按顶点读出邻接的室。"""

    def __init__(self, f, permille, model_factory=None):
        def row():
            return tuple(map(int, f.readline().split()))

        scale, den, nv, nc, nw = row()
        self.model = Model(3, scale, den) if model_factory is None else model_factory(scale, den)
        assert den*permille % 1000 == 0
        self.threshold = den*permille//1000
        self.v = array('i')
        for _ in range(nv):
            z = row()
            assert len(z) == 8
            self.v.extend(z)
        self.w = [0]+[int(f.readline()) for _ in range(nw)]
        assert all(t < den for t in self.w)
        self.head = array('i', [-1])*nv
        self.link = array('i')
        self.ids = array('I')
        self.room = array('I')
        self.d = array('B')
        self.offset = array('I', [0])
        self.weights = array('I')
        self.bad, self.low = {}, array('I')
        stats = Counter()
        for i in range(nc):
            v = row()
            n, r = divmod(len(v)-6, 2)
            assert n >= 3 and not r
            wi, ids, ds = v[:6], v[6:6+n], v[6+n:]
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
                if w <= self.threshold:
                    self.low.append(6*i+h)
                if w <= 0:
                    stats["zero" if w == 0 else "negative"] += 1
                    self.bad[i, h] = 1-w
            assert count >= 2 and amount == den
            stats["marked"] += count
            self.ids.extend(ids)
            self.weights.extend(wi)
            self.offset.append(len(self.ids))
            self.d.extend(ds)
            for j, k in enumerate(ids):
                self.link.append(self.head[k])
                self.head[k] = len(self.link)-1
                # 逆时针边界，顶点的入边和出边按无向平行类编码。
                self.room.append(900*i+30*(ds[j-1] % 30)+ds[j] % 30)
            if (i+1) % 500000 == 0:
                print("已核验凸室", i+1, flush=True)
        assert not f.read().strip()
        print("顶点", nv, "凸室", nc, "总边数", len(self.ids), "低权室",
              len(self.low), dict(stats), flush=True)

    def point(self, k):
        return tuple(self.v[8*k:8*k+8])

    def polygon(self, i):
        a, b = self.offset[i], self.offset[i+1]
        return tuple(self.point(k) for k in self.ids[a:b]), tuple(self.d[a:b])

    def flags(self):
        for k, j in enumerate(self.head):
            buf = {}
            while j >= 0:
                i, tag = divmod(self.room[j], 900)
                before, after = divmod(tag, 30)
                if before not in buf:
                    buf[before] = [0]*13
                if after not in buf:
                    buf[after] = [0]*13
                x, y = buf[before], buf[after]
                x[0] -= 1
                y[0] += 1
                for h, r in enumerate(self.weights[6*i:6*i+6], 1):
                    if r:
                        x[h] -= 1
                        y[h] += 1
                        x[6+h] -= self.w[r]
                        y[6+h] += self.w[r]
                j = self.link[j]
            for d, values in buf.items():
                if any(values):
                    yield self.point(k), d, values
        del self.head, self.link, self.room, self.weights, self.w


def before_sum(table, t, p, w):
    """目标求和先任取同轨道记录。反射时系数反号。最后展开全部群元。"""
    j, r = divmod(t, 6)
    p = turn(-3*j, p)
    if r > 3:
        r, p, w = 6-r, turn(3, bar(p)), -w
    opposite = tuple(-a for a in p)
    p = min(p, opposite)
    if r in (0, 3):
        z = turn(r, bar(p))
        z = min(z, tuple(-a for a in z))
        if z == p:
            # 有反射固定的记录与其反射反号相消。
            return
        if z < p:
            p, w = z, -w
    record(table, r, p, w)


def balance(cells):
    source, mask, subtotal, target = {}, {}, {}, {}
    model = cells.model
    for count, (p, d, row) in enumerate(cells.flags(), 1):
        if row[0]:
            for j in range(0, 30, 5):
                record(source, d+2*j, turn(j, p), row[0])
        for h in range(6):
            marked, w = row[1+h], row[7+h]
            if not (marked or w):
                continue
            t, z = d-10*h, turn(-5*h, p)
            record(mask, t, z, marked)
            if w:
                before_sum(subtotal, t, add(z, model.shift), w)
        if count % 500000 == 0:
            print("已处理非零端点记录", count, "暂存", len(subtotal), flush=True)
    print("求和前的目标记录", len(subtotal), flush=True)
    for (d, p), w in subtotal.items():
        for j in range(0, 30, 3):
            record(target, 2*j+d, turn(j, p), w)
            record(target, 2*j-d, turn(j, bar(p)), -w)
    model.check_domains(source, mask, target)


def load_mesh(path, permille):
    with lzma.open(path, "rt", encoding="ascii") as f:
        return Cells(f, permille)


# 只在候选筛选时用格号，几何相交及合法性都用精确的有序域判断。
DIV = 10**5


@lru_cache(maxsize=150000)
def grid_point(z, scale):
    return (floor_value(scaled(250*DIV, real2(z)), scale),
            floor_value(scaled(100*DIV, z[4:]), scale))


def bounds(poly, scale):
    xx, yy = zip(*(grid_point(z, scale) for z in poly))
    return min(xx), max(xx), min(yy), max(yy)


def overlap(x, y):
    return (x[0] <= y[1] and y[0] <= x[1]
            and x[2] <= y[3] and y[2] <= x[3])


def guess(z):
    # 浮点数只猜使投影最大的方向。下文验算该方向及两个邻方向。
    from math import atan2, pi, sin
    from cycleflow import raw
    return round(15/pi*atan2(2*sin(pi/15)*raw(z[4:]), raw(real2(z)))) % 30


@lru_cache(maxsize=80000)
def peak(z):
    w = turn(-guess(z), z)
    t = real2(w)
    if (sign(sub(t, real2(turn(1, w)))) >= 0 and
            sign(sub(t, real2(turn(-1, w)))) >= 0):
        return t
    # 猜测落在错误的一侧时遍历全部方向。
    for k in range(30):
        s = real2(turn(k, z))
        if sign(sub(s, t)) > 0:
            t = s
    return t


def within(p, h):
    return all(sign(sub(h, peak(z))) >= 0 for z in p)


def avoids(p, planes):
    k = guess(p[0])
    return outside(p, [planes[k]]) or outside(p, planes)


def valid(model, p):
    a, b, c = model.radii
    if not (within(p, b) and avoids(p, model.planes[0])):
        return False
    q = tuple(add(v, model.shift) for v in p)
    return within(q, a) or (within(q, c) and avoids(q, model.planes[1]))


def repair(path, cells):
    model, threshold = cells.model, cells.threshold

    @lru_cache(maxsize=20000)
    def obstacle(key):
        i, h = divmod(key, 6)
        p, d = cells.polygon(i)
        return (tuple(turn(-5*h, z) for z in p),
                tuple((t-10*h) % 60 for t in d))

    bins = defaultdict(list)
    boxes = []
    for j, key in enumerate(cells.low):
        box = bounds(obstacle(key)[0], model.scale)
        boxes.append(box)
        for b in buckets(box, DIV):
            bins[b].append(j)
    print("低权域粗格", len(bins), flush=True)
    groups = {}
    charges = defaultdict(dict)
    sizes = Counter()
    debits = compared = 0
    with open(path, encoding="ascii") as f:
        for num, row in enumerate(f, 1):
            i, h, *word = map(int, row.split())
            gain = cells.bad.pop((i, h))
            pts, dirs = cells.polygon(i)
            assert word and word[0] == 5*h and len(word) % 2 == 0
            sizes[len(word)] += 1
            layer, delta = 0, ZERO
            seen = set()
            for step, e in enumerate(word):
                assert 0 <= e < 60
                a, b = e % 5 + 5*(e//30), 10+e % 3
                if step % 2 == 0:
                    assert layer == a
                    layer, delta = b, add(delta, model.dirs[e])
                    continue
                assert layer == b
                layer, delta = a, sub(delta, model.dirs[e])
                p = tuple(turn(-e, add(v, delta)) for v in pts)
                ds = tuple((d-2*e) % 60 for d in dirs)
                if e >= 30:
                    p = tuple(bar(z) for z in reversed(p))
                    ds = tuple((30-ds[(len(ds)-2-j) % len(ds)]) % 60
                               for j in range(len(ds)))
                convex(p, ds)
                assert valid(model, p), (i, h, step, e)
                # 同一 h、边号和位移下，各室 i 的扣权像内部不交。
                tag = groups.setdefault((h, e, delta), len(groups))
                assert tag not in seen
                seen.add(tag)
                debits += 1
                box = bounds(p, model.scale)
                others = set()
                for b in buckets(box, DIV):
                    others.update(bins.get(b, ()))
                    tab = charges[b]
                    tab[tag] = max(tab.get(tag, 0), gain)
                for j in others:
                    if not overlap(box, boxes[j]):
                        continue
                    q, es = obstacle(cells.low[j])
                    compared += 1
                    assert separates(p, ds, q) or separates(q, es, p), (i, h, step, j)
            assert layer == 0 and delta == ZERO
            if num % 25000 == 0:
                print("已核验闭走", num, flush=True)
    assert not cells.bad
    maximum = max((sum(tab.values()) for tab in charges.values()), default=0)
    print("闭走长度及条数", sorted(sizes.items()))
    print("扣权次数", debits, "分组数", len(groups), "分离检验", compared)
    print("最大扣权分子上界", maximum, "扣权前分子下界", threshold+1)
    assert maximum < threshold
    return maximum


def verify(folder):
    cells = load_mesh(Path(folder)/"mesh.txt.xz", 24)
    balance(cells)
    repair(Path(folder)/"cycles.txt", cells)
    print("精确权重、合法域与闭走核验通过。")

