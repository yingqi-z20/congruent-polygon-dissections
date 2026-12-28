"""Draw the mathematical diagrams from coordinates, with no external artwork."""
from math import pi, cos, sin, atan2
from cmath import exp
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont


fontdir = Path(reportlab.__file__).parent / "fonts"
for name, file in [("Roman", "Vera"), ("Strong", "VeraBd"), ("Math", "VeraIt")]:
    pdfmetrics.registerFont(TTFont(name, str(fontdir / (file + ".ttf"))))
ink, teal, rust, edge, gray, pale, cream, white, mid = map(
    HexColor, ["#182F44", "#146C73", "#AC472A", "#A3BCC3", "#516579",
               "#EBF4F2", "#F9EFE9", "#FFFFFF", "#70AFAF"])
turn = 2*pi


class Sheet:
    def __init__(self, path, w, h):
        self.c = canvas.Canvas(str(path), pagesize=(w, h), invariant=1, initialFontName='Roman')
        self.c.setTitle(path.stem)
        self.c.setLineCap(1)
        self.c.setLineJoin(1)

    def text(self, p, label, size=10, color=ink, font="Roman", side="center"):
        c = self.c
        c.setFillColor(color)
        c.setFont(font, size)
        fun = {"left": c.drawString, "center": c.drawCentredString,
               "right": c.drawRightString}[side]
        fun(p.real, p.imag - size*.34, label)

    def path(self, points, color=ink, width=1., fill=None, dash=None, close=False):
        c = self.c
        c.saveState()
        if dash:
            c.setDash(*dash)
        p = c.beginPath()
        for j, z in enumerate(points):
            (p.lineTo if j else p.moveTo)(z.real, z.imag)
        if close:
            p.close()
        if color:
            c.setStrokeColor(color)
        c.setLineWidth(width)
        if fill:
            c.setFillColor(fill)
        c.drawPath(p, stroke=int(bool(color)), fill=int(bool(fill)))
        c.restoreState()

    def circ(self, z, r=2, fill=teal, edge=None, lw=1):
        c = self.c
        if edge:
            c.setStrokeColor(edge)
            c.setLineWidth(lw)
        if fill:
            c.setFillColor(fill)
        c.circle(z.real, z.imag, r, fill=int(bool(fill)), stroke=int(bool(edge)))

    def vec(self, z, w, color=ink, lw=1, size=5):
        u = (z-w)/abs(z-w)
        self.path([z, w+.5*u], color, lw)
        self.path([w, w+u*size*(1+.42j), w+u*size*(1-.42j)], None,
                  fill=color, close=True)

    def arc(self, center, radius, a, b, color=teal, lw=1.2, dash=None):
        n = max(9, int(abs(b-a)*80))
        self.path([center+radius*exp(1j*(a+(b-a)*i/n)) for i in range(n+1)],
                  color, lw, dash=dash)

    def save(self):
        self.c.showPage()
        self.c.save()


def roots(c, r, n, phase=0):
    return [c+r*exp(1j*(phase+i*turn/n)) for i in range(n)]


def cover(out):
    s = Sheet(out / "cover.pdf", 480, 323)
    o = 240+161.5j
    r = 129
    s.circ(o, r+15, None, edge, .55)
    s.circ(o, r, None, mid, .8)
    z = roots(o, r, 7)
    s.path(z, teal, 1.8, pale, close=True)
    for k in range(42):
        a = exp(1j*turn*k/42)
        main = k % 6 == 0
        s.path([o+(r+9 if main else r+12)*a, o+(r+22 if main else r+18)*a],
               teal if main else edge, 1.6 if main else .8)
    for j in (1, 2, 3):
        s.path([z[j], z[-j]], mid, .8, dash=(2.7, 3.2))
        for k in (j, -j):
            s.path([o, z[k]], edge, .7)
    s.path([o-181, o+181], rust, 1, dash=(5, 3))
    for j, v in enumerate(z):
        s.circ(v, 3.45, rust if j in [1, 6] else teal, white, .85)
    s.circ(o, 2.4, ink)
    s.text(o-10-11j, "0", 10, ink)
    s.text(z[0]+5+12j, "1", 10, ink)
    s.arc(o, 33, 0, turn/7, rust, 1.25)
    s.text(o+54+20j, "2π/7", 11, rust)
    for j, label, extra in [(1, "z", 1), (6, "z", -1)]:
        p = z[j]+57+18j*extra
        s.path([z[j]+4+2j*extra, p-23, p-9], rust, .7)
        s.text(p, label, 14, rust, "Math")
        if j == 6:
            s.path([p-3+5j, p+5+5j], rust, .9)
    s.save()


def pieces(out):
    s = Sheet(out / "pieces.pdf", 468, 115)
    # A disconnected tile: a square frame made of four trapezoids and a triangle.
    frame = [-57-33j, 9-33j, 9+33j, -57+33j]
    hole = [-41-17j, -7-17j, -7+17j, -41+17j]
    tri = [24-18j, 66-18j, 35+20j]
    for j, pos in enumerate((106+60j, 362+60j)):
        m = lambda z: pos+(-z.conjugate() if j else z)
        for points, fill in [(frame, pale), (hole, white), (tri, cream)]:
            s.path([m(z) for z in points], teal if fill!=cream else rust, 1.4, fill, close=True)
        for a,b in zip(frame,hole):
            s.path([m(a),m(b)], mid, .7)
        s.circ(m(tri[2]), 2.7, rust)
    s.path([234+7j, 234+110j], edge, .9, dash=(4, 4))
    s.path([141+80j,327+80j], rust, .8, dash=(2, 3))
    s.text(106+10j, "X", 12, ink, "Math")
    s.text(362+10j, "f(X)", 12, ink, "Math")
    s.save()


def seam(out):
    s = Sheet(out / "seam.pdf", 468, 118)
    a,b,d,e = 26+25j, 186+25j, 158+99j, 67+99j
    s.path([a,b,d], teal, 1.3, pale, close=True)
    s.path([a,d,e], rust, 1.3, cream, close=True)
    u = (d-a)/abs(d-a)
    s.vec(d-21*u-4j*u,a+21*u-4j*u,teal,1.1,6)
    s.vec(a+21*u+4j*u,d-21*u+4j*u,rust,1.1,6)
    for x, t, shift in [(a,"a",-8-8j),(d,"b",7+8j)]:
        s.circ(x, 2.3, ink)
        s.text(x+shift,t,11,ink,"Math")
    s.text(127+39j, "I", 10, teal, "Strong")
    s.text(81+84j, "II", 10, rust, "Strong")
    s.vec(220+59j, 251+59j,gray,1.05)
    s.path([a+256,b+256,d+256,e+256],ink,1.4,pale,close=True)
    s.path([a+256,d+256],edge,.9,dash=(2,3))
    s.text(355+59j,"0",14,gray,"Strong")
    s.save()


def triangle(out):
    s = Sheet(out / "triangle.pdf", 468, 146)
    o = 116+63j
    s.circ(o, 53, None, edge, .8)
    u = [a-o for a in roots(o, 53, 3, -turn/12)]
    s.path([o+v for v in u],edge,.75,dash=(2,3),close=True)
    for k,v in enumerate(u):
        s.vec(o,o+v,[teal,rust,ink][k],1.65,6)
        s.text(o+1.26*v, "abc"[k], 11, [teal,rust,ink][k], "Math")
    s.arc(o,16,-turn/12,turn/4,rust,.9)
    s.text(o+31+15j,"120°",9,rust)
    s.vec(214+65j,249+65j,gray)
    a = 325+51j
    for k,v in enumerate(u):
        b = a+v*1.58
        s.vec(a,b,[teal,rust,ink][k],1.65,7)
        s.text((a+b)/2-1j*v*.25, "abc"[k], 11, [teal,rust,ink][k], "Math")
        a=b
    s.text(371+69j, "0",12,gray,"Strong")
    s.save()


def circle(out):
    s = Sheet(out / "arc.pdf", 468, 171)
    o = 97+85j
    r = 66
    s.circ(o, r, None, edge, .8)
    s.path([o-82,o+82],gray,.75)
    s.arc(o,r,0,turn/2,teal,1.6)
    for j,p in enumerate(roots(o,r,42)):
        s.circ(p, 2.45 if j<=21 else 1.8, teal if j<=21 else edge)
    for k in [6,36]:
        p = o+r*exp(1j*turn*k/42)
        s.circ(p,3.35,rust,white,.8)
        s.text(o+1.22*(p-o), str(k), 9,rust,"Strong")
        s.path([p, p.real+o.imag*1j],rust,.7,dash=(2,3))
    for k in [0,21]:
        s.text(o+(-1 if k else 1)*79+12j, str(k), 9, ink,"Strong")
    s.path([202+15j,202+155j], edge,.55)
    p = 333-201j
    d = turn/42
    for j in (-1,0,1):
        a = turn/4-j*d
        w = p+290*exp(1j*a)
        s.path([p+222*exp(1j*a), w],edge,.7,dash=(2,3))
        s.circ(w,2.7,teal)
        s.text(w+17j,["s - 1","s","s + 1"][j+1],10,ink,"Math")
    # Centre intervals meet at the two half-steps; extend slightly for the w bound.
    s.arc(p,290,turn/4-1.75*d,turn/4+1.75*d,mid,1)
    s.arc(p,290,turn/4-d/2,turn/4+d/2,teal,2.2)
    for sign in [-1,1]:
        a = turn/4+sign*d/2
        s.path([p+220*exp(1j*a), p+317*exp(1j*a)], rust,.85,dash=(3,3))
    s.arc(p, 250, turn/4-d/2, turn/4, rust,1.4)
    s.text(377+41j, "π/42",11,rust)
    s.text(354.5+144j, "2π/42",11,teal)
    s.vec(333+128j, 333+128j+43, teal,.95,4)
    s.vec(333+128j+43, 333+128j, teal,.95,4)
    s.save()


def draw(out):
    for diagram in [cover, pieces, seam, triangle, circle]:
        diagram(out)

