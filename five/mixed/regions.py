"""从最终两组 open 记录恢复有理参数域。标准输出为 CSV，行号从 1 起。"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import csv
import sys
import re

F = 2**20
root = Path(__file__).resolve().parent


def rows(tag):
    data = (root/"logs"/f"{tag}.txt").read_text().splitlines()
    m,d = map(int,tag)
    summary = re.fullmatch(r"m=(\d+) d=(\d+) blocks \d+ trials \d+ lc \d+ dfs \d+ open (\d+) depth \d+ cpu [0-9.]+",data[-1])
    if not summary or list(map(int,summary.groups()))!=[m,d,len(data)-1]:
        raise ValueError(tag)
    for number,line in enumerate(data[:-1],1):
        w = line.split()
        if w[0]!="open":
            raise ValueError(tag,number)
        u = w.index("T")
        dim = int(w[1])
        polys = []
        for i in range(3,u,3):
            x,y,h = map(int,w[i:i+3])
            a,b = Q(x,h),Q(y,h)
            assert 0<=a<=b and a+b<=11
            polys.append((a,b))
        assert min(len(polys)-1,2)==dim
        bands = []
        for i in range(u+1,len(w),2):
            a,b = int(w[i]),int(w[i+1])
            assert 0<=a<b<=11*F
            assert not bands or a>bands[-1][1]*F
            bands.append((Q(a,F),Q(b,F)))
        assert bands
        yield number,dim,Q(int(w[2]),F),polys,bands


if __name__=="__main__":
    writer = csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(("m","d","原记录行号","角度域维数","空隙上界","a 最小","a 最大",
                    "b 最小","b 最大","角度域闭包的顶点","t 闭区间"))
    for tag in ["04","13"]:
        dimensions = Counter()
        count = 0
        for i,d,g,p,q in rows(tag):
            x,y = zip(*p)
            writer.writerow((*tag,i,d,g,min(x),max(x),min(y),max(y),
                             " ".join(f"({a},{b})" for a,b in p),
                             " ".join(f"[{a},{b}]" for a,b in q)))
            dimensions[d] += 1
            count += len(q)
        print(tag,dict(sorted(dimensions.items())),count,file=sys.stderr)
