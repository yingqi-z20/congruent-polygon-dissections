"""由短证书生成可悬停查看匹配关系的 48 阶 SVG。"""

from pathlib import Path
from math import sqrt, atan2
from check import N, GAP, DIR, pairs, verify, shift

S = 30
PAD = 28
HEIGHT = S * N * sqrt(3) / 2
COLORS = ("#b86418", "#087963", "#345699")
FILLS = ("#ffe8b6", "#bcf0e4", "#dce5fc")


def xy(v):
    return (PAD + S * (v[0] + v[1] / 2), PAD + HEIGHT - S * v[1] * sqrt(3) / 2)


def center(poly):
    return tuple(sum(g) / len(poly) for g in zip(*poly))


def coord(v):
    return f"{v[0]:.2f},{v[1]:.2f}"


def vertices(z):
    i, j, s = z
    return {(i + 1, j), (i, j + 1), (i + int(s), j + int(s))}


def outline(poly):
    v = list(map(xy, poly))
    x, y = center(v)
    return " ".join(map(coord, sorted(v, key=lambda p: atan2(p[1] - y, p[0] - x))))


def arrow(c, d):
    x, y = xy(c)
    dx = d[0] + d[1] / 2
    dy = -d[1] * sqrt(3) / 2

    def p(a, b):
        return coord((x + a * dx - b * dy, y + a * dy + b * dx))

    return f"M{p(-6, 0)}L{p(6, 0)}M{p(2, -3.5)}L{p(6, 0)}L{p(2, 3.5)}"


def image():
    R, T, M = verify()
    w = S * N + 2 * PAD
    h = int(HEIGHT + 2 * PAD + 1)
    yield f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">'
    yield "<title>正三角形等分的 48 阶拼图</title>"
    yield "<desc>三个方向各有 188 对菱形，箭头指向配对对象。48 个深红三角形在三个方向上都能配对。</desc>"
    yield """<style>
    .arm{fill:none;stroke-linecap:round;stroke-linejoin:round;stroke-width:1.8}
    .cell{stroke-width:.85;stroke-linejoin:round}
    .pair:hover .cell{fill:#ff9d66;stroke:#692019;stroke-width:2}
    .single:hover .cell{fill:#ff9d66}
    </style>"""
    yield f'<rect width="{w}" height="{h}" fill="#fffefa"/>'
    high = []
    for j, (u, v, u1, v1) in enumerate(pairs()):
        _, a, k, _ = R[u]
        color = COLORS[a]
        yield f'<g id="p{j}" class="pair" fill="{FILLS[a]}" stroke="{color}"><title>U{u[:2]} ↔ U{u1[:2]}</title>'
        cc = []
        for z, t in ((u, v), (u1, v1)):
            points = vertices(z) | vertices(t)
            assert len(points) == 4
            d = tuple(x * (1 if R[z][2] > 0 else -1) for x in DIR[a])
            c = center(points)
            cc.append(coord(xy(c)))
            yield f'<polygon class="cell" points="{outline(points)}"/>'
            yield f'<path class="arm" d="{arrow(c, d)}"/>'
        yield "</g>"
        high.append((f"p{j}", cc))
    for j, z in enumerate(sorted(T)):
        pts = vertices(z)
        yield f'<g class="single" id="s{j}"><title>U{z[:2]}</title><polygon class="cell" points="{outline(pts)}" fill="#a32450" stroke="#65112d"/></g>'
        for a, d in enumerate(DIR):
            p = shift(z, d, M[z, a])
            high.append(
                (f"s{j}", [coord(xy(center(pts))), coord(xy(center(vertices(p))))])
            )
    yield f'<polygon points="{outline([(0, 0), (N, 0), (0, N)])}" fill="none" stroke="#273b47" stroke-width="2" pointer-events="none"/>'
    yield '<g pointer-events="none" fill="none" stroke-linecap="round">'
    for key, (p, q) in high:
        yield f'<g opacity="0"><set attributeName="opacity" to="1" begin="{key}.mouseover" end="{key}.mouseout"/><path d="M{p} L{q}" stroke="#fff" stroke-width="6"/><path d="M{p} L{q}" stroke="#a32450" stroke-width="3"/></g>'
    yield "</g></svg>"


if __name__ == "__main__":
    Path(__file__).with_name("macro.svg").write_text(
        "\n".join(image()) + "\n", encoding="utf-8"
    )
