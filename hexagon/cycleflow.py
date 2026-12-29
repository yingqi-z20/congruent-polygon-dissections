"""精确核验两个同心区域之间的权重、合法域及局部闭走。只用标准库。"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import lzma

if not __debug__:
    raise RuntimeError("复核须启用断言，请去掉 -O")

# V = exp(pi i/15)，g = V + 1/V。四元组是按 1,g,g²,g³ 排列的多项式。
# 八元组 (a,b) 表示 a+bV，坐标已乘 scale。权重另有公分母。
ZERO = (0,) * 8
Q = 10**24
G = 1956295201467611275857133


def quartic(z):
    return z**4 + z**3*Q - 4*z*z*Q**2 - 4*z*Q**3 + Q**4


assert 19*Q < 10*G < 20*Q and quartic(G) < 0 < quartic(G+1)


def times_g(x):
    a, b, c, d = x
    return -d, a+4*d, b+4*d, c-d


def scaled(n, x):
    return tuple(n*t for t in x)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def turn(k, z):
    """乘 V^k。V²=gV-1，V^15=-1。"""
    k %= 30
    a, b, c, d, u, v, w, t = z
    for _ in range(k % 15):
        a, b, c, d, u, v, w, t = -u, -v, -w, -t, a-t, b+u+4*t, c+v+4*t, d+w-t
    if k < 15:
        return a, b, c, d, u, v, w, t
    return -a, -b, -c, -d, -u, -v, -w, -t


def bar(z):
    a, b, c, d, u, v, w, t = z
    return a-t, b+u+4*t, c+v+4*t, d+w-t, -u, -v, -w, -t


def real2(z):
    a, b, c, d, u, v, w, t = z
    return 2*a-t, 2*b+u+4*t, 2*c+v+4*t, 2*d+w-t


def raw(x):
    a, b, c, d = x
    return ((d*G+c*Q)*G+b*Q*Q)*G+a*Q**3


def sign(x):
    a, b, c, d = x
    if not (a or b or c or d):
        return 0
    t = raw(x)
    # 在 [1.9,2] 上用导数上界检验，区间不足时拒绝。
    assert abs(t) > (abs(b)+4*abs(c)+12*abs(d))*Q**2
    return 1 if t > 0 else -1


def det_sign(d, z):
    """方向 d*pi/30 与 z 的有向叉积的符号。"""
    if d % 2:
        return -sign(real2(turn((15-d)//2, z)))
    return sign(turn(-d//2, z)[4:])


def convex(points, directions):
    n = len(points)
    assert n >= 3 and len(directions) == n
    for k, (p, d) in enumerate(zip(points, directions)):
        assert 0 <= d < 60
        q = points[(k+1) % n]
        delta = sub(q, p)
        assert det_sign(d, delta) == 0 and det_sign(d-15, delta) == 1
        assert (directions[(k+1) % n] - d) % 60 in range(1, 30)
    # 方向严格递增且恰转一周，闭合折线是严格凸的逆时针边界。
    assert sum((d-directions[k-1]) % 60 for k, d in enumerate(directions)) == 60


def record(table, d, p, value):
    """按无向平行类和端点记录。有向边起点加，终点减。"""
    if not value:
        return
    key = d % 30, p
    new = table.get(key, 0) + value
    if new:
        table[key] = new
    elif key in table:
        del table[key]


def meet(i, h, j, k):
    """2 Re(V^-i z)=h 与 2 Re(V^-j z)=k 的交点。"""
    a = 2*(i-j)
    y = sub(turn(i, h+(0,)*4), turn(2*i-j, k+(0,)*4))
    # (1 - V^a)z=y。V^a 的 30 次方是 1。
    t, z = y, ZERO
    for n in range(29, 0, -1):
        z = add(z, scaled(n, t))
        t = turn(a, t)
    assert all(c % 30 == 0 for c in z)
    p = tuple(c // 30 for c in z)
    assert real2(turn(-i, p)) == h and real2(turn(-j, p)) == k
    return p


def supports(halfplanes):
    """相交的半平面方向去重，平行时取紧约束。"""
    result = {}
    for i, h in halfplanes:
        if i not in result or sign(sub(h, result[i])) < 0:
            result[i] = h
    return result


def boundary(table, halfplanes, value):
    """给定有界凸域的全部法向约束，把其边界加入 table。"""
    H = supports(halfplanes)
    vertices = defaultdict(set)
    for i, j in combinations(H, 2):
        if (i-j) % 15 == 0:
            continue
        p = meet(i, H[i], j, H[j])
        if all(sign(sub(h, real2(turn(-k, p)))) >= 0 for k, h in H.items()):
            vertices[i].add(p)
            vertices[j].add(p)
    for i, pts in vertices.items():
        if len(pts) < 2:
            continue
        assert len(pts) == 2
        p, q = pts
        if sign(turn(-i, sub(q, p))[4:]) < 0:
            p, q = q, p
        assert sign(turn(-i, sub(q, p))[4:]) > 0
        record(table, 2*i+15, p, value)
        record(table, 2*i+15, q, -value)


class Model:
    def __init__(self, mod, scale, den):
        assert mod in (3, 6) and scale > 0 and den > 0
        self.mod, self.scale, self.den = mod, scale, den
        self.unit = (scale,)+(0,)*7
        # 每个界为内切圆半径的两倍，整体乘 scale。
        if mod == 6:
            self.radii = [scaled(scale, a) for a in (
                (-2, -6, 0, 2), (-3, 9, 3, -3), (-3, 6, 3, -2), (0, -12, 0, 4))]
            self.X, self.Y = [(1, 0), (-1, 1), (1, 2)], [(1, 3), (-1, 2), (1, 1), (-1, 0)]
        else:
            # d = 2 cos(12°) - 2 cos(36°)
            self.radii = [scaled(scale*t, (0, 4, 0, -1)) for t in (5, 8, 13)]
            self.X, self.Y = [(1, 1), (-1, 0)], [(1, 2), (-1, 1), (1, 0)]
        self.dirs = [turn(i + (1 if i < 30 else -1), self.unit) for i in range(60)]
        self.shift = self.dirs[0]
        self.planes = [[(k, h) for k in range(30) if mod != 6 or i != 3 or k % 2]
                       for i, h in enumerate(self.radii)]
        for i, h in enumerate(self.radii):
            assert sign(h) > 0
            if i:
                # 前一区的一个顶点 h_old*(1+i tan 6°)，检查它在下一区全部支撑半平面内。
                x = meet(0, self.radii[i-1], 1, self.radii[i-1])
                assert all(sign(sub(h, real2(turn(-k, x)))) > 0 for k in range(30))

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


def balance(model, vertices, flags):
    source, mask, target = {}, {}, {}
    while flags:
        key, row = flags.popitem()
        i, d = divmod(key, 30)
        p = vertices[i]
        if row[0]:
            for j in range(0, 30, 5):
                record(source, d+2*j, turn(j, p), row[0])
        for h in range(6):
            marked, w = row[1+h], row[7+h]
            if not (marked or w):
                continue
            t = d-10*h
            z = turn(-5*h, p)
            record(mask, t, z, marked)
            if w:
                q = add(z, model.shift)
                r = bar(q)
                for j in range(0, 30, model.mod):
                    record(target, 2*j+t, turn(j, q), w)
                    record(target, 2*j-t, turn(j, r), -w)
    model.check_domains(source, mask, target)


def mesh(path, mod, percent):
    """读入全部凸室，按端点先合并相邻室的贡献。"""
    with lzma.open(path, "rt", encoding="ascii") as f:
        def line():
            return tuple(map(int, f.readline().split()))
        scale, den, nv, nc, nw = line()
        model = Model(mod, scale, den)
        assert den*percent % 1000 == 0
        threshold = den*percent//1000
        vertices = [line() for _ in range(nv)]
        assert all(len(p) == 8 for p in vertices)
        weights = [None]+[int(f.readline()) for _ in range(nw)]
        assert all(w < den for w in weights[1:])
        flags, bad, low = {}, {}, []
        stats = Counter()
        for i in range(nc):
            row = line()
            n, rem = divmod(len(row)-6, 2)
            assert n >= 3 and rem == 0
            weight_ids, ids, ds = row[:6], row[6:6+n], row[6+n:]
            assert all(0 <= j < nv for j in ids) and all(0 <= h <= nw for h in weight_ids)
            pts = tuple(vertices[j] for j in ids)
            convex(pts, ds)
            entries = [(h, weights[t]) for h, t in enumerate(weight_ids) if t]
            stats["marked"] += len(entries)
            assert len(entries) >= 2 and sum(w for _, w in entries) == den
            for h, w in entries:
                if w <= threshold:
                    rotated = tuple(turn(-5*h, z) for z in pts)
                    low.append((rotated, tuple((d-10*h) % 60 for d in ds)))
                if w <= 0:
                    stats["negative" if w < 0 else "zero"] += 1
                    bad[i, h] = (pts, ds, 1-w)
            for k, d in enumerate(ds):
                for ix, s in ((ids[k], 1), (ids[(k+1) % n], -1)):
                    key = 30*ix+d % 30
                    a = flags.get(key)
                    if a is None:
                        a = flags[key] = [0]*13
                    a[0] += s
                    for h, w in entries:
                        a[1+h] += s
                        a[7+h] += s*w
        assert not f.read().strip()
    print("顶点", nv, "凸室", nc, "低权域", len(low), dict(stats), flush=True)
    balance(model, vertices, flags)
    return model, threshold, bad, low


def floor_value(x, divisor):
    """下取整，复查相邻两条不等式。"""
    n = raw(x)//(Q**3*divisor)
    a, b, c, d = x
    r = a-n*divisor, b, c, d
    if sign(r) < 0:
        n -= 1
    assert sign((a-n*divisor, b, c, d)) >= 0
    assert sign((a-(n+1)*divisor, b, c, d)) < 0
    return n


def box(poly, scale):
    # 直角坐标 (500 Re(z), 100 Im(z)/sin(12°))，各自按单位方格取整。
    xs = [floor_value(scaled(250, real2(p)), scale) for p in poly]
    ys = [floor_value(scaled(100, p[4:]), scale) for p in poly]
    return min(xs), max(xs), min(ys), max(ys)


def buckets(bounds, step=1):
    a, b, c, d = bounds
    for i in range(a//step, b//step+1):
        for j in range(c//step, d//step+1):
            yield i, j


def separates(poly, dirs, other):
    return any(all(det_sign(d, sub(q, p)) <= 0 for q in other)
               for p, d in zip(poly, dirs))


def inside(poly, planes):
    return all(sign(sub(h, real2(turn(-i, p)))) >= 0
               for i, h in planes for p in poly)


def outside(poly, planes):
    return any(all(sign(sub(real2(turn(-i, p)), h)) >= 0 for p in poly)
               for i, h in planes)


def legal(model, poly):
    # 验证整片都是边号 0 的合法起点，以一般点为准。
    a, b, c = model.planes[:3]
    tgt = tuple(add(p, model.shift) for p in poly)
    if model.mod == 6:
        return (inside(poly, a) or (outside(poly, b) and inside(poly, c))) and (
            (outside(tgt, a) and inside(tgt, b)) or
            (outside(tgt, c) and inside(tgt, model.planes[3])))
    return (outside(poly, a) and inside(poly, b)) and (
        inside(tgt, a) or (outside(tgt, b) and inside(tgt, c)))


def repair(path, model, threshold, bad, low):
    """在边号 0 的坐标下核验每笔扣权和总量。"""
    small = defaultdict(list)
    for i, (p, _) in enumerate(low):
        for t in buckets(box(p, model.scale), 4):
            small[t].append(i)
    load = Counter()
    sizes = Counter()
    with open(path, encoding="ascii") as f:
        for row in f:
            i, h, *word = map(int, row.split())
            pts, dirs, gain = bad.pop((i, h))
            assert word and word[0] == 5*h and len(word) % 2 == 0
            sizes[len(word)] += 1
            u, delta = 0, ZERO
            for step, e in enumerate(word):
                assert 0 <= e < 60
                a, b = e % 5+5*(e//30), 10+e % model.mod
                if step % 2 == 0:
                    assert u == a
                    u, delta = b, add(delta, model.dirs[e])
                    continue
                assert u == b
                u, delta = a, sub(delta, model.dirs[e])
                # 此次逆走在等变展开中只有一个像落到边号 0。
                p = tuple(turn(-e, add(v, delta)) for v in pts)
                ds = tuple((d-2*e) % 60 for d in dirs)
                if e >= 30:
                    p = tuple(bar(z) for z in reversed(p))
                    ds = tuple((30-ds[(len(ds)-2-j) % len(ds)]) % 60 for j in range(len(ds)))
                convex(p, ds)
                assert legal(model, p), (i, h, step, e)
                bounds = box(p, model.scale)
                others = set()
                for t in buckets(bounds, 4):
                    others.update(small.get(t, ()))
                for j in others:
                    q, es = low[j]
                    assert separates(p, ds, q) or separates(q, es, p), (i, h, step, j)
                for cell in buckets(bounds):
                    load[cell] += gain
            assert u == 0 and delta == ZERO
    assert not bad
    maximum = max(load.values(), default=0)
    print("闭走长度及条数", sorted(sizes.items()))
    print("最大扣权分子上界", maximum, "扣权前分子下界", threshold+1)
    assert maximum < threshold
    return maximum


def verify(folder, mod, permille):
    model, threshold, bad, low = mesh(Path(folder)/"mesh.txt.xz", mod, permille)
    repair(Path(folder)/"cycles.txt", model, threshold, bad, low)
    print("精确权重、合法域与闭走核验通过。")
