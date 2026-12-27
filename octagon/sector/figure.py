"""Draw the two integer board certificates; no third-party libraries."""
from pathlib import Path
from verify import BOARDS, M, audit

def display():
    audit(1)
    s = ['<svg xmlns="http://www.w3.org/2000/svg" width="1150" height="596" viewBox="0 0 1150 596" font-family="Helvetica Neue,Arial,sans-serif">',
         '<title>Verification boards with five-cell pieces for regular 6a-gons</title>',
         '<rect width="100%" height="100%" fill="#fbfaf7"/>']
    palette = ['#87cfba','#f4bd73','#a6bbeb','#e99e98','#bbd98e','#ceb0df']
    for k, parts in enumerate(BOARDS):
        n = M-k
        sets = []
        for i,j,u,v,h,t in parts:
            sets.append({(i,j):'p',(i+u,j+v):'q',(i+u,j):'W',
                         (i+u+h,j+v):'X',(i,j+t):'Y'})
        owner = {p:t for t,region in enumerate(sets) for p in region}
        nbr = [set(owner[z] for i,j in cells for z in
                   ((i-1,j),(i+1,j),(i,j+1),(i,j-1)) if z in owner)
               for cells in sets]
        colors = {}
        while len(colors)<len(sets):
            t = max((p for p in range(len(sets)) if p not in colors),
                    key=lambda i:(len({colors[x] for x in nbr[i] if x in colors}),len(nbr[i])))
            colors[t] = min(set(range(len(palette)))-{colors[x] for x in nbr[t] if x in colors},
                            key=lambda c:sum(x==c for x in colors.values()))
        ox = 44+570*k
        s.append(f'<text x="{ox}" y="37" font-size="24" font-weight="600" fill="#173449">D<tspan dy="5" font-size="16">{n}</tspan></text>')
        s.append(f'<text x="{ox+61}" y="37" font-size="17" fill="#425e6d">{len(parts)} × 5 = {len(parts)*5}</text>')
        for i in range(n):
            s.append(f'<text x="{ox+i*34+17}" y="586" text-anchor="middle" font-size="12" fill="#465c69">{i}</text>')
            s.append(f'<text x="{ox-15}" y="{551-i*34}" text-anchor="middle" font-size="12" fill="#465c69">{i}</text>')
        borders = []
        for t,region in enumerate(sets):
            for (i,j),v in region.items():
                x, y = ox+i*34, 530-j*34
                s.append(f'<rect x="{x}" y="{y}" width="34" height="34" fill="{palette[colors[t]]}" stroke="#fff" stroke-width="0.7"/>')
                if v in 'pq':
                    s.append(f'<circle cx="{x+17}" cy="{y+17}" r="11" fill="#153448"/>')
                color = '#fff' if v in 'pq' else '#173449'
                s.append(f'<text x="{x+17}" y="{y+21}" text-anchor="middle" font-size="14" font-weight="600" fill="{color}">{v}</text>')
                for di,dj in ((0,1),(1,0),(0,-1),(-1,0)):
                    if (i+di,j+dj) not in region:
                        borders.append(f'M{x+17*(1+di-dj)} {y+17*(1-dj-di)}l{34*dj} {34*di}')
        s.append('<path d="'+' '.join(borders)+'" fill="none" stroke="#233f4c" stroke-width="1.75"/>')
    s.append('</svg>')
    Path(__file__).with_name('boards.svg').write_text('\n'.join(s)+'\n')
if __name__ == '__main__':
    display()
