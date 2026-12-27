"""Generate the view from the audited coordinate list."""
from pathlib import Path
import json
from check import audit, read, maps, transform, frame

here=Path(__file__).resolve().parent
file=here/'polygons.txt'
audit(file)
polys=read(file)
def exponent(j):
    if j%10==0:
        return ''
    return 'r'+('' if j==1 else str(j%10).translate(str.maketrans('0123456789','⁰¹²³⁴⁵⁶⁷⁸⁹')))+' · '
moves=[]
for j,e,off in maps():
    t=transform((0,0,0,0),j,e,off)
    p='(z + 2)' if off else 'z'
    desc=exponent(j)+(('conj'+(p if off else '(z)')) if e==-1 else p)
    moves.append((j,e,t,desc))
data=dict(sqrt=5,cyclotomic=10,polys=polys,frame=frame(),moves=moves)
template=here.parent.joinpath('viewer.template.html').read_text()
title='正十边形的十四等分'
out=template.replace('__CERTIFICATE__',json.dumps(data,ensure_ascii=False,separators=(',',':'))).replace('__TITLE__',title)
(here/'index.html').write_text(out)
print(f'Generated {len(out)} characters.')
