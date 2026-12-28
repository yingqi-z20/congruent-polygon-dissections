"""Recount numerical tables in 证明详解.md without a Lean installation.

This is a cross-check against the recorded version, not a parser for Lean in
general. Only the angular arithmetic and the gap witness are re-evaluated.
Geometric implications, arithmetic certificates for other tables, and the
proof terms are checked by the Lean project.
"""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[2]
LIB=ROOT/"formal"/"Hepta"
BOOK=(ROOT/"证明详解.md").read_text(encoding="utf-8")


def source(name):
    return (LIB/(name+".lean")).read_text(encoding="utf-8")


def require(value,explanation):
    if not value:
        raise ValueError(explanation)


def section(n):
    return BOOK.split(f"## {n:02d}　",1)[1].split("**源码对读**",1)[0]


def table(n):
    return [[v.strip() for v in s.strip()[1:-1].split("|")] for s in section(n).splitlines()
            if s.startswith("|") and s.endswith("|")][2:]


def unit_powers(prime,root,order):
    require(all(prime%k for k in range(2,int(prime**.5)+1)), "not prime")
    w=[pow(root,i,prime) for i in range(order)]
    require(len(set(w))==order and pow(root,order,prime)==1, "root order")
    return w


def rotations():
    # The check for same-orientation partners is distinct from the catalog
    # at period 42, although each loop happens to have 148176 iterations.
    w=unit_powers(10333,14,84)
    counts=Counter()
    for a,b,c in product(range(0,84,12),range(84),range(84)):
        for g,h in [((0,a,b),(0,c)),((0,a,b,c),(0,)),((0,b,c),(0,a))]:
            counts["all"]+=1
            d=84//gcd(a,b,c,84)
            if d%2:
                counts["odd"]+=1
                continue
            D=84 if d%4==0 else 42
            counts[D]+=1
            def hit(k):
                if D%k: return False
                j=D//k
                def val(group):
                    return sum(w[j*x%84] for x in group)*sum(w[-j*x%84] for x in group)%10333
                return val(g)==val(h)
            require(not hit(4) and not (hit(3) and hit(6)) and
                    sum(map(hit,(21,28,42)))<=1,("mask",g,h))
    require(counts["all"]==148176 and "148176" in section(9),counts)
    part=source("CheckedTwin0")+source("CheckedTwin1")
    tags=re.findall(r"theorem test(\d+) : batch (\d+) = true := by decide \+kernel",part)
    require(sorted(tags)==[(str(i),str(i)) for i in range(7)],tags)
    require(re.findall(r"exact test(\d+)",source("TwinPass"))==list("0123456"),"twin uses")
    print("09 rotation masks:",counts["all"],"triples with placement type,",
          counts["odd"],"skipped odd,",counts[42],"mod 42,",counts[84],"mod 84")


def order84():
    w=unit_powers(337,37,84)
    def norm(t,k):
        return (1+sum(w[k*a%84] for a in t))*(1+sum(w[-k*a%84] for a in t))%337
    def rep(t):
        return min(tuple(sorted(u*x%84 for x in t)) for u in range(84) if gcd(u,84)==1)
    counts=Counter()
    wide=0
    for t in product(range(1,84,2),repeat=3):
        a,b,c=t
        if a%14==b%14==c%14:continue
        wide+=1
        if (w[7*a%84]+w[7*b%84]-w[7*c%84])%337==0:
            require(any(norm(t[:2],j)!=norm(t[2:],j) for j in (2,10)),("mixed",t))
        if sum(w[14*x%84] for x in t)%337==0 and (norm(t,2)==1 or norm(t,4)==1):
            counts[rep(t)]+=1
    published={}
    for names,*fields in table(20):
        for name in names.split(" 与 "):
            published[name]=fields
    data=source("Catalog84").split("def jobs : List Job := [")[1].split("def wt")[0]
    jobs=re.findall(r"⟨⟨([0-9,]+)⟩,\[([0-9,]+)\],(\d+),(\d+),(\d+)⟩",data)
    require(len(jobs)==len(published)==len(counts)==6,"six jobs")
    tickets=[]
    for i,(name,singles,contact,doub,edge) in enumerate(jobs):
        t=tuple(map(int,name.split(",")))
        require(t in counts,t)
        one=[int(x)+2 for x in singles.split(",")]
        start=int(contact)
        adjacent=[start,start+1] if start else []
        separated=[int(doub)+2,int(doub)+4]
        require(sorted(one+adjacent+separated)==[j for j in range(1,43) if norm(t,j)==1],
                ("frequencies",t))
        fmt=lambda L:",".join(map(str,L)) or "无"
        require(published[name]==[fmt(one),fmt(adjacent),fmt(separated),edge],name)
        tickets.extend((i,j) for j in range(36 if adjacent else 1))
    names=Counter()
    deg=Counter()
    matches=Counter()
    for f in LIB.glob("Rank84_*.lean"):
        s=f.read_text(encoding="utf-8")
        for i,j,u,v in re.findall(r"def cert(\d+)_(\d+) : Table := ⟨Pack.grid(\d),(\d),",s):
            require(u==v,(i,j))
            names[int(i),int(j)]+=1
            deg[int(u)]+=1
        for i,j,a,b in re.findall(r"theorem ticket(\d+)_(\d+) : Ticket jobs\[(\d+)\] (\d+) :=",s):
            require((i,j)==(a,b),f)
            matches[int(i),int(j)]+=1
    used=[(int(i),int(j)) for i,j in re.findall(r"exact ticket(\d+)_(\d+)",source("Rank84"))]
    require(Counter(tickets)==names==matches==Counter(used) and deg=={3:74,4:2},deg)
    require("74 支做到三次，2 支做到四次" in section(20),"degrees")
    print("20 order 84:",wide,"wide,",sum(counts.values()),"oriented and 0 mixed survivors,",
          len(jobs),"orbits,",len(tickets),"tickets, degrees 3/4:",deg[3],deg[4])


def arcs():
    # A reference to a script in a Book and an integer index in a Tree
    # look similar when printed. Only the latter counts as a terminal box.
    compact,extended=[],[]
    for n in (3,6,9,12,15,18):
        records={}
        leaves=internal=trees=joins=checks=0
        roots=[]
        sectors=8 if n==3 else 22
        reps=[u for u in range(1,n//2+1) if gcd(n,u)==1]
        for f in sorted(LIB.glob(f"Interval{n}_*.lean" if n<9 else f"SectorAP{n}_*.lean")):
            s=f.read_text(encoding="utf-8")
            for i,row in re.findall(r'^private def s(\d+) : Sheet := (.+)$',s,re.M):
                tag=f.stem.rsplit("_",1)[0],int(i)
                require(records.setdefault(tag,row)==row,("conflicting script",tag))
            leaves+=len(re.findall(r"\(\.leaf \d+\)",s))
            internal+=s.count("(.fork .")
            trees+=s.count(": Tree :=")
            joins+=s.count("(combine ")
            checks+=s.count("decide +kernel")
            roots.extend(re.findall(r'^public theorem (full\S+) : Clear ⟨(\d+),(\d+),(\d+)⟩ beginZone :=',s,re.M))
        targets=[]
        for u,i in product(reps,range(sectors)):
            name=f"full{n}_{i:02d}" if n<9 else f"full{n}_{u}_{i:02d}"
            targets.append((name,str(n),str((42 if n<9 else 1260)*u//n),str(i if n<9 else 30*i)))
        require(Counter(roots)==Counter(targets),(n,len(roots),targets[:1],roots[:1]))
        require(leaves==internal+trees and joins+len(roots)==trees and checks==2*trees,
                (n,leaves,internal,trees,joins,checks))
        text="\n".join(records.values())
        stops=text.count(".stop")
        require(stops==len(records)+text.count("(.infer "),(n,"scripts"))
        sides=Counter(map(int,re.findall(r"\(\.see \d+ (\d+) ",text)))
        require(sum(sides.values())==text.count("(.see ") and set(sides)<=set(range(8)),(n,sides))
        planes=sum(sides.values())+6*sides[0]
        if n<9:
            callers=source(f"All{n}")
            require(all(f"exact {r[0]}" in callers for r in roots),n)
            compact.append([n,len(roots),leaves,len(records),stops,planes])
        else:
            extended.append([n,",".join(map(str,reps)),len(roots),len(records),leaves])
        print("21" if n<9 else "25", "arc",n,"sectors",len(roots),"boxes",leaves,
              "scripts",len(records),"stops",stops,"planes",planes)
    for i,rows in [(21,compact),(25,extended)]:
        require(table(i)==[list(map(str,row)) for row in rows],(i,rows))


def bow():
    rows=[]
    for k,r in [(1,0),(2,0),(2,1)]:
        count=terms=0
        for sign in "PN":
            tag=f"B{k}{sign}{r}"
            s="\n".join(f.read_text(encoding="utf-8") for f in sorted(LIB.glob(f"Arch{tag}*.lean")))
            plans=s.count(": Plan :=")
            require(plans==s.count("by decide +kernel")==s.count("(Sealed.fork ")+1,tag)
            leaves=s.count("(.leaf ")
            require(leaves==s.count("(.fork ")+plans,tag)
            count+=leaves
            terms+=sum(s.count(f"(.{y} ") for y in ["bound","intoX","intoY","tangent","base","pin"])
        rows.append([count,terms])
    rows.append(list(map(sum,zip(*rows))))
    require([[f"{v:,}" for v in row] for row in rows]==[row[1:] for row in table(27)],rows)
    print("27 arch trees:",rows[:-1],"totals",rows[-1])
    branches=[]
    for label in ["H 3","F 2","F 3","S 2","S 3"]:
        s=source("Tip"+label.replace(" ",""))
        binary,ternary,leaves=[s.count("."+name+" ") for name in ("split","pick","done")]
        require(leaves==binary+2*ternary+1,(label,binary,ternary,leaves))
        branches.append([label,binary,ternary,leaves])
    branches.append(["合计",*map(sum,zip(*(row[1:] for row in branches)))])
    require(table(29)==[list(map(str,row)) for row in branches],branches)
    print("29 tip trees: binary, ternary, terminal",branches[-1][1:])



def parse_gap(s):
    """Parse just the printed tree constructors in GapProof.lean.

    Consume complete definitions, retain sharing as references, and reject
    syntax outside the generator's small grammar. No evaluation of input.
    """
    trees={}
    rules=r'piece\d+|\.[a-z]+|true|false|-?\d+|\[[0-9(),]*\]|[()⟨⟩,]'
    for name,body in re.findall(r'^private def (piece\d+|plan) : Tree := (.+)$',s,re.M):
        body=re.sub(r'\((-?\d+)\)',r'\1',body)
        words=re.findall(rules,body)
        require("".join(words)=="".join(body.split()),("syntax",name))
        it=iter(words)

        def expect(x):
            require(next(it)==x,("expected",x,name))

        def nat():
            k=int(next(it))
            require(k>=0,("negative natural",name))
            return k

        def witness():
            word=next(it)
            code=re.findall(r'\((\d+),(\d+)\)',word)
            require(word=="["+",".join(f"({i},{j})" for i,j in code)+"]",word)
            return [(int(i),int(j)) for i,j in code]

        def node():
            word=next(it)
            if word in trees:
                return word
            require(word=="(",("expected tree",name,word))
            op=next(it)
            if op==".collide":
                data=(nat(),nat(),nat())
            elif op==".deny":
                data=(witness(),)
            elif op==".ban":
                expect("⟨")
                x=int(next(it))
                expect(",")
                y=int(next(it))
                expect("⟩")
                data=((x,y),int(next(it)),nat(),witness(),nat(),witness())
            else:
                require(op in (".pick",".cut"),("op",op))
                r=nat()
                v=next(it)
                if op==".pick":
                    require(v in ("true","false"),v)
                    arg=v=="true"
                else:
                    arg=int(v)
                data=(r,arg,node(),node(),node())
            expect(")")
            return (op,*data)

        require(name not in trees,("duplicate",name))
        trees[name]=node()
        require(next(it,None) is None,("trailing tokens",name))
    require("plan" in trees and len(trees)==s.count(" : Tree :="),len(trees))
    return trees


def gap_run(trees,denials=None):
    # Re-evaluate GapData on the concrete witness. Coordinates and row
    # combinations are arbitrary-precision integers. Strictness is a bit.
    start=[(1,0,0,0,True),(-2,1,0,0,True),(1,-2,0,1,True),
           (0,0,1,0,True),(0,0,-1,2,True)]
    used=Counter()
    counts=Counter()

    def go(p,b,k):
        step=-1 if b else 1
        return tuple(x+(step if i==k else 0) for i,x in enumerate(p))

    def banned(p):
        i,j=p
        return ((i-j)%3!=0 or (i==0 and abs(j)==3) or (j==0 and abs(i)==3)
                or (i==-j and abs(i)==3) or (1<=abs(i)<=3 and (i==j or j==-2*i))
                or (1<=abs(j)<=3 and i==-2*j))

    def level(p,k,m=1):
        return (m*p[0],m*p[1],0,-m*k,False)

    def total(rows,code):
        acc=[0]*4
        strict=False
        for i,n in code:
            require(0<=i<len(rows) and n>=0,("invalid sum",i,n))
            row=rows[i]
            for j in range(4):
                acc[j]+=n*row[j]
            strict|=row[4] and n>0
        return (*acc,strict)

    def check(t,C,H):
        if isinstance(t,str):
            used[t]+=1
            require(used[t]==1,("reused",t))
            return check(trees[t],C,H)
        op,*data=t
        counts[op]+=1
        if op==".deny":
            a,b,c,d,strict=total(H,data[0])
            if denials is not None:
                denials[d==0,strict]+=1
            require((a,b,c)==(0,0,0) and (d<0 or (d==0 and strict)),("deny",data))
        elif op==".collide":
            r,s,u=data
            require(r<len(C) and C[0][1]==C[r][1] and s<3 and u<3 and s!=u
                    and go(*C[0],s)==go(*C[r],u),("collide",data))
        elif op==".ban":
            p,k,m,u,n,v=data
            require(banned(p) and m>0 and n>0 and total(H,u)==level(p,k,m)
                    and total(H,v)==level(p,k,-n),("ban",data))
        else:
            r,v,*subs=data
            require(0<=r<=3*len(C),("reference",r,len(C)))
            j,k=divmod(r-1,3)
            p=(0,0) if r==0 else go(*C[j],k)
            if op==".pick":
                for k,sub in enumerate(subs):
                    check(sub,[(go(p,not v,k),v),*C],H)
            else:
                require(op==".cut",op)
                i,j=p
                check(subs[0],C,[(-7*i,-7*j,1,7*v-2,False),*H])
                check(subs[1],C,[(7*i,7*j,-1,-7*v,False),*H])
                if banned(p):
                    require(subs[2]==(".deny",[]),"unexpected unused branch")
                    counts["skipped"]+=1
                else:
                    check(subs[2],C,[level(p,v),level(p,v,-1),*H])

    check("plan",[],start)
    require(used.keys()==trees.keys(),"unused piece")
    return counts


def gap():
    proof=source("GapProof")
    denials=Counter()
    trees=parse_gap(proof)
    root=trees["plan"]
    sample=[(1,7),(2,7),(4,1),(0,1)]
    require(root[:3]==(".pick",0,True) and root[3][:3]==(".cut",2,0)
            and root[3][4]==(".deny",sample),"strict example path")
    stats=gap_run(trees,denials)
    require(denials=={(False,False):561,(False,True):301,(True,True):506},denials)
    require(stats=={".pick":952,".cut":965,".collide":1563,".deny":1368,".ban":36,"skipped":868},stats)
    require(proof.count("(.deny ")==stats[".deny"]+stats["skipped"],"number of denials")
    note=section(25)
    require(f"{len(proof.encode('utf-8'))} 字节" in note and
            all(f"{stats[x]} {y}" in note for x,y in [(".pick","次选列"),(".cut","次角度切分"),
                (".collide","个占用冲突"),(".deny","个不等式矛盾"),(".ban","个双向夹逼"),
                ("skipped","次省略等号")]),"gap text")
    print("25 GapProof replay:",*(x+"="+str(stats[x]) for x in sorted(stats)))
    print("25 denials: negative weak",denials[False,False],"negative strict",denials[False,True],
          "zero strict",denials[True,True])


def main():
    rotations()
    order84()
    arcs()
    gap()
    bow()
    print("OK chapters 09 20 21 25 27 29")


def trace_names():
    names=["RotBound.checked","RotBound.lookup",*(f"RotBound.test{i}" for i in range(7))]
    names.extend("Q84.ticket"+k for k in re.findall(r"exact ticket(\d+_\d+)",source("Rank84")))
    names.append("Gap.sealed_tree")
    for n in (3,6):
        names.extend(f"Arc.full{n}_{i:02d}" for i in range(8 if n==3 else 22))
    for n in (9,12,15,18):
        for u in range(1,n//2+1):
            if gcd(n,u)==1:
                names.extend(f"Fine.full{n}_{u}_{i:02d}" for i in range(22))
    names.extend("Bow.Arch"+t for t in ("B1P0","B1N0","B2P0","B2N0","B2P1","B2N1"))
    names.extend("Tip.chart"+t+"_closed" for t in ("H3","F2","F3","S2","S3"))
    require(len(names)==len(set(names))==391,"duplicate or missing name")
    return ["Hepta."+n for n in names]


if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--names",action="store_true",help="print declarations for Paths.lean")
    if p.parse_args().names:
        print(*trace_names(),sep="\n")
    else:
        main()

