"""Generate the interactive view from the audited coordinate list."""
from pathlib import Path
import json
from check import audit, read, maps, move, turn

here=Path(__file__).resolve().parent
file=here/'polygons.txt'
audit(file)
polys=read(file)
frame=[turn((42,0,84,-42),j) for j in range(12)]
def exponent(j):
    if j%12==0:
        return ''
    return 'r'+('' if j==1 else str(j%12).translate(str.maketrans('0123456789','⁰¹²³⁴⁵⁶⁷⁸⁹')))+' · '
moves=[]
for j,rev,off in maps():
    rotation=(j+(-1 if rev else 1)*off)%12
    t=move((0,0,0,0),j,rev,off)
    p='(r · z + 12)' if off else 'z'
    desc=exponent(j)+(('conj'+(p if off else '(z)')) if rev else p)
    moves.append((rotation,-1 if rev else 1,t,desc))
data=dict(sqrt=3,polys=polys,frame=frame,moves=moves)
template=here.parent.joinpath('viewer.template.html').read_text()
title='正十二边形的十四等分'
out=template.replace('__CERTIFICATE__',json.dumps(data,ensure_ascii=False,separators=(',',':'))).replace('__TITLE__',title)
(here/'index.html').write_text(out)
print(f'Generated {len(out)} characters.')
