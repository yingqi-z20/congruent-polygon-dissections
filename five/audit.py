"""仅检查随稿附的区间日志与未决表是否齐全、自洽，不代替几何复核。"""
from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import product
import subprocess
import re
import sys

base = Path(__file__).resolve().parent


def check(cond, detail):
    if not cond:
        raise ValueError(detail)


def rotor():
    data = (base/"cover.tsv").read_text().splitlines()
    counts = Counter()
    stream = iter(data)
    for n in [11,13,17,19,23,29]:
        for j,typ in product(range(1,n),(0,2)):
            a = -2**32
            while a < 2**32:
                u,v,t,lo,hi,d,s = map(int,next(stream).split())
                check((u,v,t,lo)==(n,j,typ,a) and lo<hi<=2**32 and 1<=d<=3 and s>=0,(u,v,t,lo))
                counts[n,j,typ]+=1
                a=hi
    check(not list(stream) and len(counts)==212 and len(data)==18576,"cover.tsv")
    print("旋转伙伴",len(counts),"组",len(data),"个区间")


def intervals(n,b=None):
    if b is None:
        path=base/"h3"/"logs"/f"{n}.txt"
        m=16
        form=r"n=(\d+) v=(\d+)/16 boxes (\d+) +certificates (\d+) +cpu [0-9.]+"
    else:
        path=base/"offset"/"logs"/f"{n}-{b}.txt"
        m=64
        form=rf"n=(\d+) beta={b} a=(\d+)/64 leaves=(\d+) made=(\d+) unresolved=0 cpu [0-9.]+"
    lines=path.read_text().splitlines()
    check(len(lines)==2*m,path)
    boxes=made=0
    for k in range(m):
        entry=re.fullmatch(form,lines[2*k].strip())
        check(entry,(path,k))
        nn,i,num,cnt=map(int,entry.groups())
        check((nn,i)==(n,k) and num>0 and cnt>0,(path,k))
        detail=lines[2*k+1].split()
        if b is not None:
            check(detail[0]=="dual" and 0<=int(detail[1])<=num,(path,k))
            detail=detail[2:]
        status=[list(map(int,re.split(r"[:/]",it))) for it in detail]
        limit=12 if b is None and n==19 and k in (1,2) else 9
        check(status and len({kind for kind,_,_ in status})==len(status),(path,k))
        check(all(0<=kind<=limit and 0<=hit<=tries for kind,hit,tries in status),(path,k))
        # 六阶中的重心清单按类型 1 计入 made，有的版本未输出该类试探数。
        count=sum(v for j,v,w in status)
        check(count==cnt if b!=0 else count<=cnt,(path,k,count,cnt))
        boxes+=num
        made+=cnt
    print(path.relative_to(base),m,"个角带",f"{boxes:,} 个末端盒，{made:,} 张清单")
    return boxes,made


def mixed():
    src=base/"mixed"
    sys.path.insert(0,str(src))
    from regions import rows
    done=set()
    for line in (src/"logs"/"通过.txt").read_text().splitlines():
        m,d,blocks,trials=re.fullmatch(r"m=(\d+) d=(\d+) blocks (\d+) trials (\d+) lc \d+ dfs \d+ open 0 depth \d+ cpu [0-9.]+",line).groups()
        check((m,d) not in done and int(blocks)>0,(m,d))
        done.add((m,d))
    valid={(str(i),str(j)) for i in range(4) for j in range(4-i,5)}
    check(done==valid-{("0","4"),("1","3")},"通过组")
    print("正十一边形顶点分组",len(done),"组已排除，2 组未决")
    for key,dims,bands,point in [("04",[1,98,489],1097,260),("13",[1,74,885],1733,13)]:
        batch=list(rows(key))
        check(Counter(item[1] for item in batch)==dict(enumerate(dims)),key)
        check(sum(len(item[-1]) for item in batch)==bands,key)
        check(batch[point-1][3]==[(Fraction(13,12),Fraction(79,12))],key)
        print(key,len(batch),"个未决区域",bands,"个方向区间，孤立点在原日志第",point,"行")
    result=subprocess.run([sys.executable,"-B","regions.py"],cwd=src,capture_output=True,check=True)
    check(result.stdout.decode().splitlines()==(src/"未决区域.csv").read_text().splitlines(),"未决区域 CSV")


if __name__=="__main__":
    rotor()
    for n in (11,13,17,19):
        intervals(n)
    for n,b in product((11,13),(0,1)):
        intervals(n,b)
    mixed()
