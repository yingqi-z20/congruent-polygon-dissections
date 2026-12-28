"""检查区间日志、中间域表与末两组逐行表是否齐全、自洽。几何检验须另行重放。"""
from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import product
from hashlib import sha256
from csv import DictReader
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
    print("正十一边形顶点分组，前篇排除",len(done),"组，2 组进入末段")
    for key,dims,bands,point in [("04",[1,98,489],1097,260),("13",[1,74,885],1733,13)]:
        batch=list(rows(key))
        check(Counter(item[1] for item in batch)==dict(enumerate(dims)),key)
        check(sum(len(item[-1]) for item in batch)==bands,key)
        check(batch[point-1][3]==[(Fraction(13,12),Fraction(79,12))],key)
        print(key,len(batch),"个输入区域",bands,"个方向区间，孤立点在原日志第",point,"行")
    result=subprocess.run([sys.executable,"-B","regions.py"],cwd=src,capture_output=True,check=True)
    check(result.stdout.decode().splitlines()==(src/"未决区域.csv").read_text().splitlines(),"未决区域 CSV")


def finish():
    here=base/"positive"
    logs=here/"logs"
    cases=[tuple(map(int,t)) for t in re.findall(r"\{(\d+),(\d+),(\d+)\}",
                                                (here/"cases.hpp").read_text())]
    expected=[(0,1,t) for t in range(4,10)]+[(1,1,5),(1,1,6),(1,4,10),(2,2,2),(2,2,9)]
    check(cases==expected,cases)
    near=(logs/"integer.txt").read_text().splitlines()
    check(len(near)==12 and near[-1]=="near 11 open 0",near)
    for (a,b,t),line in zip(cases,near):
        check(re.fullmatch(rf"a {a} b {b} t {t} calls [1-9]\d* ok",line),line)
    print("整数角邻域",len(cases),"组，每组累计检查十二个面，余域 0")
    summary=[near[-1]]
    with (logs/"trace.tsv").open(newline="") as stream:
        table=DictReader(stream,delimiter="\t")
        names="pair row sha256 resume scan_input retry domains tiny shifts near trials nodes probes over open".split()
        check(table.fieldnames==names,"trace header")
        for pair,expected_n in [("04",588),("13",960)]:
            data=(base/"mixed"/"logs"/(pair+".txt")).read_bytes().splitlines(keepends=True)
            check(len(data)==expected_n+1 and f" open {expected_n} ".encode() in data[-1],pair)
            counts=Counter()
            completed=remaining=0
            for num,line in enumerate(data[:-1],1):
                row=next(table)
                tag=(pair,num)
                check(len(row)==len(names) and (row["pair"],int(row["row"]))==tag,tag)
                check(line.startswith(b"open ") and line.endswith(b"\n") and
                      row["sha256"]==sha256(line).hexdigest(),tag)
                rec={k:int(row[k]) for k in names[3:]}
                check(min(rec.values())>=0 and rec["open"]==0 and rec["resume"] in (0,1),tag)
                if rec["resume"]:
                    check(pair=="04",tag)
                    completed+=rec["scan_input"]==0
                    remaining+=rec["scan_input"]
                else:
                    check(rec["scan_input"]==1,tag)
                check(rec["domains"]>=rec["scan_input"]+rec["retry"],tag)
                if rec["scan_input"]==0:
                    check(sum(rec.values())==1,tag)
                if pair=="04":
                    check(rec["retry"]==rec["tiny"]==0,tag)
                else:
                    check(rec["near"]==rec["shifts"]==0,tag)
                counts.update(rec)
            if pair=="04":
                check((counts["resume"],completed,remaining,counts["scan_input"])==(53,36,92,627),counts)
            else:
                check((counts["scan_input"],counts["retry"])==(960,12),counts)
            summary.append(f"{pair} rows {expected_n} "+" ".join(f"{k} {counts[k]}" for k in names[3:]))
            print(pair,expected_n,"行摘要与输入相符，续算",counts["retry"],"域，余域 0")
        check(next(table,None) is None,"extra rows")
    check((logs/"summary.txt").read_text().splitlines()==summary,"summary")
    print("正十一边形正中心，十组日志齐全")


if __name__=="__main__":
    rotor()
    for n in (11,13,17,19):
        intervals(n)
    for n,b in product((11,13),(0,1)):
        intervals(n,b)
    mixed()
    finish()

