"""Reproduce the arithmetic in 角带六样例.md using standard-library integers.
The Lean proof LeafRows.lean reads back the endpoint rows from the real sector.
This external calculation only starts at those rows.
"""
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE / "角带六样例.md"


def require(flag, detail):
    if not flag:
        raise ValueError(detail)


def read():
    witness = (HERE / "LeafRows.lean").read_text(encoding="utf-8")
    other = (HERE / "ActualLeaf.lean").read_text(encoding="utf-8")
    code = int(re.search(r"def code : ℕ :=\s*(\d+)",witness)[1])
    require(str(code) in other, "example number changed")
    signs = r"[(a841.select4).lo,(a841.select1).hi,(a841.select3).hi,(a1355.select6).lo,(a1355.select5).hi]"
    require(all(signs in "".join(s.split()) for s in (witness,other)),"path signs")
    def read_table(name):
        data = witness.split("def "+name+" :",1)[1].split(":=",1)[1].lstrip()
        return json.JSONDecoder().raw_decode(data)[0]
    tables = [read_table(n) for n in ["endpointRows","originalRows","changedRows"]]
    values = [tuple(map(int,p)) for p in re.findall(
        r"theorem (?:original|changed) : scores [^\n]*=\s*\((-?\d+), (-?\d+), (-?\d+)\)", other)]
    require(len(values) == 2,"sample answer")
    endpoints = tables[0]
    require(len(endpoints)==5 and all(len(y)==2 for y in endpoints),"endpoint count")
    require(all(len(z)==5 and all(type(t)==int for t in z)
                for y in endpoints for z in y),"endpoint data")
    return code, tables, values


def unpack(n):
    k=n%16
    n//=16
    result=[]
    for _ in range(k):
        n,i=divmod(n,2**8)
        n,u=divmod(n,2**32)
        n,v=divmod(n,2**32)
        result.append((i,u,v))
    require(n==0,"unused high bits in this example")
    return result


def combine(pairs, terms):
    out=[[0]*5 for _ in range(3)]
    for j,u,v in terms:
        require(0<=j<len(pairs) and min(u,v)>=0,"term")
        a,b=pairs[j]
        for col in range(5):
            out[0][col]+=u*a[col]
            out[1][col]+=v*a[col]+u*b[col]
            out[2][col]+=v*b[col]
    return out


def parts(t):
    a,c,x,y,e=t
    return 100*a,25*abs(2*c-2*e-x),29*abs(2*c+2*e+x),100*abs(x),116*abs(y)


def lower(t):
    positive,*penalties=parts(t)
    return positive-sum(penalties)


def passes(v):
    l,m,r=v
    return l>0 and r>0 and (m>=0 or m*m<4*l*r)


def computed():
    code,(p,expected,altered),values=read()
    w=unpack(code)
    require(w==[(0,4294967294,4201264413),(2,2069718246,1906803988),
                (3,2969054235,3225671373)],"weights")
    unchanged=combine(p,w)
    changed=combine(p,w[:2]+[(3,0,0)])
    require(unchanged==expected and changed==altered,"affine coefficients")
    for j,out in enumerate([unchanged,changed]):
        scores=tuple(map(lower,out))
        require(scores==values[j] and passes(scores)==(j==0),"quadratic test")
    return code,p,w,unchanged,changed,values


def render():
    code,p,w,left,right,values=computed()
    tables=[]
    for j,rows in enumerate([left,right]):
        parts_md=["|分量|$D_L$|$D_M$|$D_R$|","|:--|--:|--:|--:|"]
        for label,col in zip("aCXYE",zip(*rows)):
            parts_md.append("|$%s$|"%label+"|".join(map(str,col))+"|")
        parts_md.append("|整数下界|"+"|".join(map(str,values[j]))+"|")
        tables.append("\n".join(parts_md))
    x=parts(left[0])
    width=max(len(str(n)) for n in x)
    vertical=[("  " if k==0 else "- ")+str(n).rjust(width) for k,n in enumerate(x)]
    vertical.append("= "+str(values[0][0]).rjust(width))
    endpts=[]
    for j,pair in enumerate(p):
        for k,row in zip("AB",pair):
            endpts.append("|$%s_%d$|"%(k,j)+"|".join(map(str,row))+"|")
    return [str(code),"\n".join("|%d|%d|%d|"%v for v in w),"\n".join(endpts),
            *tables,"\n".join(vertical)]


if __name__=="__main__":
    blocks=render()
    if sys.argv[1:]==["--print"]:
        print("\n\n".join(blocks))
    elif sys.argv[1:]==[]:
        txt=EXAMPLE.read_text(encoding="utf-8")
        for b in blocks:
            require(b in txt,"table or number differs from 角带六样例.md")
        print("Matched 50 endpoint coefficients, 3 terms, 30 combined coefficients, 6 bounds and both outcomes.")
        print("Archive arithmetic only. Run Lean on LeafRows.lean to check the actual input.")
    else:
        raise SystemExit("usage: leaf_numbers.py [--print]")
