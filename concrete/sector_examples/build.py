"""两套扇区构造的完整坐标及逐扇区整数复核。只需 Python 标准库。

w = exp(2πi/n)。原型条目 [r, [[x,y],...]] 的顶点依次为
(x*w^r + y*w^(r+1))/2。运动 [j,e,d] 先平移 d，若 e=-1 再作复共轭，
最后乘 w^j。每个运动作用于整份原型，母图顶点为 R*w^j。
"""
from collections import Counter
import json
import sys
from math import gcd
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).resolve().parents[2]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def five_cells(a, board):
    # octagon/sector/verify.py 读两个棋盘并核对三角形多重集。
    n, k, _, _ = board["audit"](a)
    Q = []
    for r, triangle in board["prototype"](a):
        pts = [list(p) for p in triangle]
        if det(*pts) < 0:
            pts.reverse()
        Q.append([r, pts])
    G = [list(m) for m in board["motions"](a)]
    return dict(n=n, k=k, R=15, Q=Q, G=G)


def odd_half(d):
    # even6/sector/oddhalf.md。P = T ∪ 共轭 T ∪ (-Q) ∪ (-共轭 Q)。
    n = 2*d
    triangle = [[0, 0], [2, 0], [1, 1]]
    trapezoid = [[4, 0], [6, 0], [3, 3], [2, 2]]

    def mirror(pts):
        return [[y, x] for x, y in reversed(pts)]

    Q = [[0, triangle], [n-1, mirror(triangle)],
         [d, trapezoid], [d-1, mirror(trapezoid)]]
    G = [[j, 1, 0] for j in range(n)] + [[2*j, 1, 1] for j in range(d)]
    return dict(n=n, k=3*d, R=3, Q=Q, G=G)


def place(n, piece, motion):
    r, pts = piece
    j, e, d = motion
    # 所有平移都沿同一个实轴。当前扇区的一条半径恰好在该轴上。
    if d:
        dx, dy = {0: (2, 0), n-1: (0, 2), n//2: (-2, 0), n//2-1: (0, -2)}[r]
        pts = [[x+d*dx, y+d*dy] for x, y in pts]
    if e == -1:
        r = -r-1
        pts = [[y, x] for x, y in reversed(pts)]
    return (r+j) % n, pts


def record(events, pts, sign):
    # 沿同一支撑线累加有向端点计数可恢复任一开段的边界重数。
    # 方向和端点合起来唯一确定直线，故长边可与若干短边相消。
    require(len(pts) >= 3 and len(set(map(tuple, pts))) == len(pts), "顶点数或重复点")
    for a, b in zip(pts, pts[1:] + pts[:1]):
        require(all(det(a, b, c) > 0 for c in pts if c != a and c != b),
                "小块须为按逆时针边界排列的严格凸多边形")
        dx, dy = b[0]-a[0], b[1]-a[1]
        g = gcd(dx, dy)
        if dx < 0 or (dx == 0 and dy < 0):
            g = -g
        direction = dx//g, dy//g
        events[direction, tuple(a)] += sign
        events[direction, tuple(b)] -= sign


def verify(example):
    n, k, R, Q, G = (example[key] for key in ("n", "k", "R", "Q", "G"))
    require(n >= 6 and n % 2 == 0 and R > 0, "母图参数")
    require(len(G) == len(set(map(tuple, G))) == k, "放置数量")
    for r, pts in Q:
        require(type(r) is int and 0 <= r < n and
                all(type(t) is int for p in pts for t in p), "原型坐标")
    events = [Counter() for _ in range(n)]
    for motion in G:
        j, e, d = motion
        require(all(type(t) is int for t in motion) and
                0 <= j < n and e in (1, -1) and d in (0, 1), "运动参数")
        for piece in Q:
            s, pts = place(n, piece, motion)
            require(all(x >= 0 and y >= 0 and x+y <= 2*R for x, y in pts),
                    f"第 {s} 扇区越界")
            record(events[s], pts, 1)
    # 所有小块与扇区的示性函数之差无边界跳跃，且在远处为零。
    # 因此扇区内一般点覆盖一次。有限个闭块再由闭包覆盖全部边界。
    for s, table in enumerate(events):
        record(table, [[0, 0], [2*R, 0], [0, 2*R]], -1)
        require(not any(table.values()), f"第 {s} 扇区有未消去的有向边界")


def data():
    board = run_path(str(ROOT / "octagon" / "sector" / "verify.py"))
    out = [odd_half(d) for d in range(3, 16, 2)]
    out.extend(five_cells(a, board) for a in range(1, 6))
    for example in out:
        verify(example)
    return sorted(out, key=lambda ex: (ex["n"], ex["k"]))


def check_page(examples, update=False):
    page = Path(__file__).with_name("index.html")
    html = page.read_text(encoding="utf-8")
    marker = '<script id="certificates" type="application/json">'
    require(html.count(marker) == 1, "页面证书位置")
    start = html.index(marker) + len(marker)
    end = html.index("</script>", start)
    if update:
        encoded = json.dumps(examples, separators=(",", ":"))
        page.write_text(html[:start] + encoded + html[end:], encoding="utf-8")
        html = page.read_text(encoding="utf-8")
        end = html.index("</script>", start)
    embedded = json.loads(html[start:end])
    require(embedded == examples, "页面数据与生成结果不一致")
    for ex in embedded:
        verify(ex)


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--update"]), "只支持可选参数 --update")
    examples = data()
    check_page(examples, bool(sys.argv[1:]))
    for ex in examples:
        print(f"OK ({ex['n']},{ex['k']})  R={ex['R']}  "
              f"每份 {len(ex['Q'])} 块，{ex['n']} 个扇区均为一重覆盖")
