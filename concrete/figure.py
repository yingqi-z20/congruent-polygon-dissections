"""Draw an SVG from the same embedded coordinates as the offline viewers."""
import colorsys
import json
import math
from pathlib import Path

here = Path(__file__).parent
hues = [181, 29, 218, 350, 92, 272, 53, 196, 9, 153, 246, 321, 117, 41]
light = [40, 60, 49, 43, 57, 62, 70, 62, 53, 49, 37, 62, 41, 47]


def color(i):
    rgb = colorsys.hls_to_rgb(hues[i]/360, light[i]/100, .53 if i%3 == 2 else .65)
    return '#' + ''.join(f'{round(255*c):02x}' for c in rgb)


def plot(n, x):
    page = (here / f'{n}-14' / 'index.html').read_text(encoding='utf8')
    data = json.JSONDecoder().raw_decode(page.split('const data=', 1)[1])[0]
    root = math.sqrt(data['sqrt'])
    f = (1+root)/2
    r = complex(f/2, math.sin(math.pi/5))

    def number(p):
        a, b, c, e = p
        if n == 10:
            return a+b*f + (c+e*f)*r
        return complex(a+b*root, c+e*root)

    scale = 238/abs(number(data['frame'][0]))

    def shape(poly):
        pts = [number(p)*scale for p in poly]
        return 'M'+' '.join(f'{z.real:.5f},{z.imag:.5f}' for z in pts)+'Z'

    ref = f'p{n}'
    yield f'<g transform="translate({x} 262) scale(1 -1)">'
    yield f'<defs><path id="{ref}" d="' + ''.join(map(shape, data['polys'])) + '"/></defs>'
    yield f'<path d="{shape(data["frame"])}" fill="#fbfbf8"/>'
    for i, (j, e, t, _) in enumerate(data['moves']):
        z = number(t)*scale
        tr = f'translate({z.real:.7f} {z.imag:.7f}) rotate({j*360/n}) scale(1 {e})'
        yield (f'<use xlink:href="#{ref}" fill="{color(i)}" stroke="{color(i)}" '
               f'stroke-width=".38" stroke-linejoin="round" transform="{tr}"/>')
    yield f'<path d="{shape(data["frame"])}" fill="none" stroke="#223b46" stroke-width="1.4"/>'
    yield '</g>'


def svg():
    yield ('<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
           'viewBox="0 0 1060 524" width="1060" height="524">')
    yield '<title>14 congruent parts in a regular decagon and a regular dodecagon</title>'
    yield '<rect width="1060" height="524" rx="12" fill="#f9f8f3"/>'
    yield from plot(10, 267)
    yield from plot(12, 793)
    yield '</svg>'


if __name__ == '__main__':
    (here/'fourteen.svg').write_text('\n'.join(svg())+'\n', encoding='utf8')
