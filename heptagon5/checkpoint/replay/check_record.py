"""Check archived evidence and cross-check independent counts.

    python3 -B checkpoint/replay/check_record.py
    python3 -B checkpoint/replay/check_record.py --local-only

Requires Python 3.10+. Reads files only. Never invokes Lean, an external
search program, or the network. For a new Lean check use review.py.
A matching record is not a mathematical proof and is not authenticated.
"""
import argparse
from collections import Counter
import csv
import gzip
from hashlib import sha256
from pathlib import Path, PurePosixPath
import json
import re
import sys

HERE=Path(__file__).resolve().parent
CK=HERE.parent
ROOT=CK.parent
FORMAL=ROOT/"formal"
LINUX=HERE/"linux"
PRIMARY=HERE/"primary"
sys.path.insert(0,str(CK))
import verify_proof as proof
import leaf_numbers
import angles42
import proof_tables
import check_refs
from contextlib import redirect_stdout
from io import StringIO

STANDARD="[propext, Classical.choice, Quot.sound]"
SECTORS=[f"Hepta.Dual{i:02d}Join" for i in range(22)]
BASE="Hepta.OffGoal"
TOP="Hepta.DualAll"
TARGET="Hepta.not_five : ¬Hepta.Five 7"
D1="47b6c4300d6826075886ea7b3bf71844204db64e70c076749f7f8690212bf5c0"
D2="3ecb57ba19d6e94b065e21f582c7da201c5ee959ca871d4d14493c5d01d10c8b"
D3="bec7782d686666c88c3d818a55f5603243fd03890c95889671c77f27192cf34f"
D4="67585062ebbfec6b18e4c411ea95c1d37f6450275f826d364f6b6dd44370efdb"
PATH_WARNING="warning: manifest out of date: source kind (git/path) of dependency 'mathlib' changed; use "+chr(96)+"lake update mathlib"+chr(96)+" to update it"
SOURCE_IMPORT=re.compile(rb"(?m)^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?(Hepta\.\w+)")

def require(ok,msg):
    if not ok:raise ValueError(str(msg))

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def parse_manifest(raw):
    out={}
    for line in raw.decode().splitlines():
        h,n=line.split("  ",1)
        path=PurePosixPath(n)
        require(re.fullmatch("[a-f0-9]{64}",h) and n not in out,line)
        require(not path.is_absolute() and n==path.as_posix() and ".." not in path.parts,line)
        out[n]=h
    return out

def read(p):
    s=p.read_text()
    require(s and not re.search(r"(?i)error:|traceback|uncaught exception|^.*exit [1-9]|failed to|declaration uses .sorry.",s,re.M),p)
    return s.replace(PATH_WARNING+"\n","")

def graph_from_files(manifest):
    nodes={}
    empty=set()
    stats=[Counter() for _ in range(22)]
    for p in [FORMAL/"Hepta.lean",*sorted((FORMAL/"Hepta").glob("*.lean"))]:
        name="Hepta" if p.parent==FORMAL else "Hepta."+p.stem
        data=p.read_bytes()
        require(sha256(data).hexdigest()==manifest[p.relative_to(FORMAL).as_posix()],p)
        header=data[:data.index(b"\nnamespace ")] if b"\nnamespace " in data else data
        edges=[m.decode() for m in SOURCE_IMPORT.findall(header)]
        require(len(edges)==len(set(edges)),name)
        nodes[name]=tuple(edges)
        if len(data)<4096:
            body=[ln.strip() for ln in data.splitlines() if ln.strip() and not ln.strip().startswith(b"--")]
            if all(v==b"module" or v.startswith(b"public import ") for v in body):empty.add(name)
        m=re.match(r"^Dual(\d\d)",p.stem)
        if not m:continue
        s=int(m[1])
        row=stats[s]
        row["files"]+=1
        row["scripts"]+=data.count(b":= clause ")
        row["blocks"]+=data.count(b"theorem goal")
        row["named"]+=data.count(b"theorem goal")+data.count(b"theorem piece")
        row["R"]+=data.count(b"(stop ")
        row["C"]+=data.count(b"(close ")
        row["F"]+=data.count(b"(.fork ")+data.count(b"(Closed.fork ")
        row["B"]+=data.count(b"(.bisect\n")+data.count(b"(Closed.bisect ")
        row["kernel"]+=data.count(b"decide +kernel")
    return nodes,empty,stats

def reachable(nodes,names):
    pending=list(names)
    done=set()
    while pending:
        n=pending.pop()
        if n not in done:
            done.add(n)
            pending.extend(nodes[n])
    return done

def coverage(nodes,empty):
    root=reachable(nodes,["Hepta"])
    base=reachable(nodes,[BASE])
    dual=reachable(nodes,SECTORS)
    require(root==set(nodes) and len(root)==4503,"module inventory")
    require((len(base),len(dual),len(base&dual),len(base|dual))==(2216,2949,665,4500),"unexpected import closures")
    require(root-base-dual=={"Hepta",TOP,"Hepta.VerifiedLines"},"uncovered imports")
    require({"Hepta","Hepta.VerifiedLines"}<=empty,"new content in an import-only module")
    require(nodes[TOP]==tuple([BASE,*SECTORS]),"unrecognized join imports")
    require(sum(map(len,nodes.values()))==22464,"project edge total")
    print("Project graph 4503 modules including Hepta, 22464 imports")
    print("Base 2216, sector union 2949, shared 665, combined 4500")
    print("Remaining: DualAll and the two import-only entries Hepta and Hepta.VerifiedLines")


def check_graph(log,nodes,empty,trace):
    actual={}
    headers=set()
    aliases=[]
    counts={}
    entries=0
    for line in log.splitlines():
        if line.startswith("Module "):
            _,n,num,used,*imports=line.split()
            require(n not in actual,n)
            entries+=int(num)
            require(0<=int(used)<=int(num),line)
            if int(used)>0:counts[n]=int(used)
            if int(num)==0:headers.add(n)
            actual[n]=tuple(imports)
        elif line.startswith("Shared "):
            require("identical=true" in line,line)
            aliases.append(line)
    require(entries==392146,entries)
    require(len(aliases)==52 and sum("active=true" in l for l in aliases)==8,"duplicate count")
    require(headers==empty,sorted(headers^empty)[:8])
    require(set(actual)==set(nodes),"different modules")
    for n in nodes:require(actual[n]==nodes[n],f"Different import lists at {n}")
    expected={n:int(k) for n,k in re.findall(r"^(Hepta\.\w+) (\d+)$",trace,re.M)}
    require(counts==expected and len(counts)==4473 and sum(counts.values())==386363,"proof-term counts")
    require(len(headers)==24,len(headers))
    unused={"Hepta."+n for n in ["OffCheck","OffCrate","OffMix","OffPair","OffTicket","CheckedTwin"]}
    require(set(actual)-headers-set(counts)==unused,"modules without active declarations")
    require(all(n in counts for n in actual if re.match(r"Hepta\.Dual\d\d",n)),"unused certificate module")
    for row in ["Matched axiom propext in Init.Core against builtin Init",
                "Matched axiom Classical.choice in Init.Prelude against builtin Init",
                "Matched axiom Quot.sound in Init.Prelude against builtin Init",
                "Dependency closure 449519, matched 8410 declarations present in builtin Init",
                "No extra axiom, unsafe or partial constant in the proof's dependency closure",
                "Owned entries 392094, active 386363, other occurrences 52, nonidentical 0",
                "Contributing modules 4473, project axiom declarations 0"]:
        require(row in log,row)
    print("Compiled imports match source imports, 24 import-only modules, 6 other inactive modules")
    print("392146 project entries minus 52 duplicate occurrences, 386363 active project declarations")
    print("Init comparison: 8410 matches including the three standard axiom declarations")

def check_trees(leaf,stats):
    data=list(csv.DictReader(leaf.splitlines()))
    expected=list(csv.DictReader((CK/"dual/counts.csv").read_text().splitlines()))
    require(len(data)==22 and len(expected)==23 and expected[-1]["sector"]=="all","sector count")
    cols=("scripts","B","F","C","R","leaves","rays","reuse","terms","depth","bisections")
    for i,row in enumerate(data):
        ref=expected[i]
        require(row["sector"]==ref["sector"]==str(i),i)
        require(set(row)==set(ref)|{"named","blocks"} and set(ref)==set(cols)|{"sector"},i)
        for k in cols:require(row[k]==ref[k],(i,k,row[k],ref[k]))
        for k in ("scripts","blocks","named","B","F","C","R"):
            require(int(row[k])==stats[i][k],(i,k,row[k],stats[i][k]))
        require(stats[i]["kernel"]==int(row["scripts"])+int(row["blocks"]),i)
        require(int(row["B"])+int(row["F"])+1==int(row["leaves"])==int(row["C"])+int(row["R"]),i)
        md=json.loads((CK/"dual"/f"list{i:02d}.json").read_bytes())
        require(md["s"]==i and md["ends"]==int(row["leaves"]),i)
        require(len(md["data"])==stats[i]["files"],i)
        require(md["size"]==sum(int(row[k]) for k in ["rays","reuse","C"]),i)
    for k in cols:
        combine=max if k in {"depth","bisections"} else sum
        require(int(expected[-1][k])==combine(int(r[k]) for r in data),k)
    t={k:sum(int(r[k]) for r in data) for k in ["blocks","named","leaves","rays","terms","reuse"]}
    require(list(t.values())==[57687,64402,1639534,3873207,19622069,721919],t)
    require(sum(r["files"] for r in stats)==2284,"sector module total")
    print("All 22 kernel term tree inventories agree with source and archived certificate counts")
    print("Tree totals",t)

def statement(log):
    for file in ["AuditStatement.lean","CompareStatement.lean"]:
        require(f"{file} {digest(HERE/file)}" in log,file)
    for s in ["Type dependencies 18552, reference 18547, common 18545, union 18554",
              "Fresh replay of statement dependencies succeeded without the main theorem",
              "Definitionally equal to reference n=7 k=5 ? true",
              "The kernel accepted Eq.refl for equality of the two propositions",
              "Definitionally equal to reference n=8 k=5 ? false",
              "Definitionally equal to reference n=7 k=4 ? false"]:
        require(s in log,s)


def regions(log):
    conclusion="Hepta.Review.statement_iff (n : ℕ) : FiveRegions (polygon n) ↔ Five n"
    require(log.splitlines()[0]==conclusion,"unordered formulation")
    names=["Hepta.Review."+t for t in ["piece_iff","fiveRegions_iff","statement_iff"]]
    require(proof.read_reports(log)=={n:proof.STANDARD for n in names},"unordered statement equivalence")
    print("Unordered families and the original prototype formulation agree")

def check_paths(log):
    rows=log.splitlines()
    require(rows[0]=="Root Hepta.not_five project declarations 386363",rows[0])
    require(rows[-1]=="Inspected 665, reached 633, outside 32",rows[-1])
    obs={}
    for row in rows[1:-1]:
        status,module,key,*extra=row.split()
        require(key not in obs and module.startswith("Hepta."),key)
        require((FORMAL/"Hepta"/(module[6:]+".lean")).is_file(),module)
        if status=="On":
            size,*names=extra
            require(len(names)==len(set(names))==int(size)+1 and names[0]=="Hepta.not_five" and
                    names[-1]==key,key)
        else:require(status=="Off" and not extra,row)
        obs[key]=status
    targets=re.findall(r"^#print axioms (\S+)$",(FORMAL/"Audit.lean").read_text(),re.M)
    require(list(obs)==targets and Counter(obs.values())=={"On":633,"Off":32},"paths")
    active="""Layout.partner Layout.finite_angles Diagram.kernel_bounds Diagram.no_third
        Q28.Residue.six Q28.Residue.eight Q28.checked Layout.not_28 Q42.checked
        Triad.two_left Pack.Wing.blocked19 Pack.Wing.blocked22 Layout.not_period42
        Layout.no_rotation Five.reflected_large Mirror.Frame.cases_all Arc.proved3
        Mirror.Frame.not_three Fine.all9 Fine.all12 Fine.all15 Fine.all18 Mirror.Hub.not_AP
        Tip.chartH3_closed Tip.chartF2_closed Tip.chartF3_closed Tip.chartS2_closed Tip.chartS3_closed
        Mirror.Hub.impossible Mirror.Frame.only_six Five.only_hex Mirror.Hex.equal
        Arc.proved6 Mirror.Hex.offset_real Mirror.Hex.model Offset.Model.balanced_all
        Offset.Dual.Tree.sound Offset.Dual.all_closed not_five_of_dual not_five""".split()
    for step in active+[f"Offset.Dual.S{i}.done" for i in range(22)]:
        require(obs.get("Hepta."+step)=="On",step)
    for step in ["Offset.Certificate.sound","Offset.Model.impossible","not_five_of_verified"]:
        require(obs.get("Hepta."+step)=="Off",step)
    print("633 of 665 audited declarations on the proof path, 32 outside")
    return obs

def check_join(log):
    for s in ["Recovered Hepta.not_five after unfolding Hepta.Offset.Dual.all_closed and substituting 23 arguments",
              "Implication depends on 18933 declarations without the argument theorems",
              "Axioms #"+STANDARD,
              "Fresh kernel replay of the abstracted implication succeeded"]:
        require(s in log,s)

def reports(goal,audit,trace,similar):
    require(TARGET in goal and "Hepta.not_five_of_dual Hepta.Offset.Dual.all_closed" in goal,goal)
    require(proof.read_reports(goal)=={"Hepta.not_five":proof.STANDARD},"goal dependencies")
    actual=proof.read_reports(audit)
    requested=re.findall(r"^#print axioms (\S+)$",(FORMAL/"Audit.lean").read_text(),re.M)
    require(list(actual)==requested and len(actual)==665,"individual declarations")
    require(sum(not axioms for axioms in actual.values())==3,"empty axiom lists")
    require(actual["Hepta.not_five"]==proof.STANDARD,"axiom list")
    require(proof.read_reports(similar).get("Hepta.not_five_similar")==proof.STANDARD,"similarity")
    for text in ["Root Hepta.not_five in Hepta","Declarations 449519 of which theorems 290379",
                 "Hepta declarations 386363 of which theorems 241801 in 4473 modules",
                 "Axioms #"+STANDARD, "Reached the 22 sector theorems",
                 "Absent Hepta.Offset.Verified","Absent Hepta.not_five_of_verified",
                 "Absent Hepta.Offset.Certificate.check","Absent Hepta.Offset.Certificate.sound"]:
        require(text in trace,text)
    for step in ["Layout.not_28","Layout.not_period42","Five.only_hex","Offset.Dual.Tree.sound",
                 "Offset.Dual.all_closed","not_five_of_dual"]:
        require(f"Reached Hepta.{step}" in trace,step)


def early_counts():
    """Layout checks for selected generated tables. Lean handles their meaning."""
    from math import gcd
    from itertools import product
    lib=FORMAL/"Hepta"
    def src(mod):
        return (lib/(mod+".lean")).read_text()
    def compare(got,want,name):
        require(Counter(got)==Counter(want),name)

    r7=range(7)
    batches=re.findall(r"^private theorem test(\d{3}) : group (\d) (\d) (\d) = true := by decide \+kernel$",
                       src("Checked28"),re.M)
    compare(batches,(("".join(v),*v) for v in product("0123456",repeat=3)),"28 batches")
    rows=re.findall(r"^private theorem row(\d+) : each42 \(batch (\d+)\) = true := by decide \+kernel$",
                    src("Checked42"),re.M)
    compare(rows,((str(i),str(i)) for i in range(42)),"42 catalog")
    for a,b in product(range(2),r7):
        tests=re.findall(r"^private theorem t(\d\d) : batch (\d) (\d) (\d) (\d) = true := by decide \+kernel$",
                         src(f"TestX42_{a}{b}"),re.M)
        compare(tests,((f"{c}{d}",str(a),str(b),str(c),str(d)) for c,d in product(r7,r7)),"X42")
    print("28: 343 batches of 343 inputs. 42: 42 catalog batches, 686 X42 batches")

    # Two final case numbers, not the complete list of angle types.
    wings=[]
    for n,j in product([19,22],range(3)):
        s=src(f"VerifyL{n}_{j}")
        expected=[f"private theorem ok{r} : data{r}.accept ⟨row42 {n},{r},L{n}_{j}⟩ := by decide +kernel"
                  for r in range(1,21) if gcd(r,42)==1]
        compare(re.findall("^private theorem ok.*$",s,re.M),expected,"wing directions")
        wings.append(len(re.findall(r"^  ⟨-?\d+,\d+,\d+,",s,re.M)))
    require(wings==[12,22,12,12,12,12],wings)
    print("42: types 19 and 22, 36 tickets across six lines,",sum(wings),"intervals")

    leaves=0
    for n,expected in [(9,34165),(12,26245),(15,46889),(18,38003)]:
        tree=leaf=fork=join=cert=0
        units=[u for u in range(1,n//2+1) if gcd(u,n)==1]
        spots=list(product(units,range(22)))
        names=[f"full{n}_{a}_{i:02d}" for a,i in spots]
        compare(re.findall(r"exact (full\S+)",src("AllFine"+str(n))),names,"full root list")
        roots=[]
        for p in (lib.glob(f"SectorAP{n}_*.lean")):
            s=p.read_text()
            roots.extend(re.findall(r"^public theorem (full\S+) : Clear ⟨(\d+),(\d+),(\d+)⟩ beginZone :=",s,re.M))
            tree+=s.count(": Tree :=")
            leaf+=len(re.findall(r"\(\.leaf \d+\)",s))
            fork+=len(re.findall(r"\(\.fork \.[a-z]+ ",s))
            join+=s.count("(combine ")
            cert+=s.count("decide +kernel")
        compare(roots,((k,str(n),str(1260*a//n),str(30*i)) for k,(a,i) in zip(names,spots)),n)
        require(expected==leaf==fork+tree and tree==join+len(spots) and cert==tree*2,n)
        leaves+=leaf
        print("AP",n,"roots",len(roots),"trees",tree,"outer joins",join,"leaves",leaf)
    require(leaves==145302,leaves)
    tips=[]
    for tag in ("H3","F2","F3","S2","S3"):
        s=src("Tip"+tag)
        d,l,h=(s.count("(."+k+" ") for k in ("done","split","pick"))
        require(d==1+l+2*h and s.count("decide +kernel")==1,tag)
        tips.append(d)
    require(tips==[139,13,84,46,545],tips)
    print("AP total",leaves,"Tip H3 F2 F3 S2 S3",tips,"total",sum(tips))


def angular_tables(log):
    """Recompute the 15 classes and the 26 rows over the cyclotomic ring."""
    with redirect_stdout(StringIO()) as out:
        angles42.main()
    require(log==out.getvalue(), "42 angular table transcript")
    print("42: 148176 ordered inputs, 15 representatives, 13 phase rows, 26 normalized runs")


def table_paths(log):
    names=proof_tables.trace_names()
    rows=log.splitlines()
    require(len(rows)==393 and rows[0]=="Root Hepta.not_five project declarations 386363"
            and rows[-1]=="Inspected 391, reached 390, outside 1","table path summary")
    require(rows[1]=="Off Hepta.CheckedTwin Hepta.RotBound.checked","unused summary")
    for key,line in zip(names[1:],rows[2:-1]):
        status,module,name,size,*route=line.split()
        require(name==key and status=="On" and module.startswith("Hepta.")
                and re.fullmatch(r"[A-Za-z0-9_]+",module[6:])
                and (FORMAL/"Hepta"/(module[6:]+".lean")).is_file(),key)
        require(len(route)==len(set(route))==int(size)+1 and route[0]=="Hepta.not_five"
                and route[-1]==key,key)
        if key.startswith("Hepta.RotBound.test"):
            require(route[-2]=="Hepta.RotBound.lookup",key)


def check_gap_example(log):
    require(digest(HERE/"GapExample.lean")=="aa06dc5f766fb5fff348e81eeb03927e3c2c12b900ab9dffd06304abfe1503a6",
            "chapter 25 example")
    expected=[]
    for name in ("site_value","sum","checked","excluded","relaxedSum","refuses","zeroWorks"):
        axioms="[propext, Classical.choice]" if name in {"site_value","sum","relaxedSum"} else STANDARD
        expected.append(f"'Review.Gap.{name}' depends on axioms: {axioms}")
    require(log.splitlines()==expected,"chapter 25 example reports")


def counted_tables(log,paths):
    with redirect_stdout(StringIO()) as out:
        proof_tables.main()
    require(log==out.getvalue(),"tables 09 20 21 25 27 29")
    table_paths(paths)
    check_gap_example(read(HERE/"gap-example.log"))
    print("Chapters 09 20 21 25 27 29: matched counts, gap witness, example and 390 active paths")


def rank_records(a,b):
    """Check summaries only. Rerunning either matrix program requires C++."""
    t=a.splitlines()
    require(t[:2]==["zero tuple (excluded by the projection lemma): hits 6, nullity 12",
            "trace_two_frequencies nullity nonzero_tuples"] and t[-1]==
            "Direct and propagated nullities agree for all 117649 inputs.","rank28 heading")
    pairs=[tuple(map(int,line.split())) for line in t[2:-1]]
    require(pairs==[(0,0,91998),(1,1,22920),(1,2,48),(2,2,2604),(3,3,66),(3,4,12)],
            "rank28 distribution")
    require(sum(n for _,_,n in pairs)==7**6-1 and all(j<=d<=2*j<=6 for j,d,n in pairs),
            "rank28 consistency")
    t=b.splitlines()
    require(t[0]=="Zero input nullity 12 (not an admissible input)." and
            t[3]=="19608 projective inputs, 117648 nonzero inputs by rescaling." and
            t[-1]=="All selected projections agree, bound 7 verified." and len(t)==17,"rank42 heading")
    for i,v in enumerate(["0,1,4,3,2,2","1,0,4,3,6,6"],1):
        require(t[i]==f"Nullity seven at ({v}) using (1,0), mode nullities 1 1 1 1 1 1 1",
                "rank42 witnesses")
    hits=[19248,358,2,0]
    bins=[18844,673,78,7,0,2,2,2]
    require(t[4:8]==[f"First passing ({p},{q}) {n}" for (p,q),n in
            zip([(1,3),(1,0),(2,6),(1,1)],hits)],"rank42 choices")
    require(t[8:-1]==[f"Nullity {i}: {n}" for i,n in enumerate(bins)] and
            6*sum(hits)==6*sum(bins)==7**6-1,"rank42 distribution")
    print("External rank summaries for 28 and 42 agree with their recorded bounds (C++ not run)")


def auditor_files():
    raw=(HERE/"auditors.sha256").read_bytes()
    require(sha256(raw).hexdigest()=="9bd5a3e102ad90a1bce31e2cc415310d71517ca3a886b4484811f54ad15af60e",
            "auditor digests")
    names=parse_manifest(raw)
    for n,h in names.items():
        d=CK if n in {"Similar.lean","TraceProof.lean"} else CK/"dual" if n=="Mini.lean" else HERE
        require(digest(d/n)==h,n)
    print("Additional review source digests",len(names))

def dependency_records():
    pins=json.loads((FORMAL/"lake-manifest.json").read_text())["packages"]
    paths=json.loads((HERE/"path-manifest.json").read_text())["packages"]
    require(digest(HERE/"path-manifest.json")==
            "072b67f34d1ad3ff14757c2556d157f1001bc87154642a8a3992e248dba430f4","path manifest")
    record=read(CK/"pinned-deps.log")
    names=[p["name"] for p in pins]
    require(len(names)==len(set(names))==9 and [p["name"] for p in paths]==names,"dependency names")
    for p,q in zip(pins,paths):
        name=p["name"]
        require(p["type"]=="git" and q["type"]=="path" and q["dir"]==".lake/packages/"+name,name)
        require(all(p[k]==q[k] for k in ("name","scope","inherited","configFile","manifestFile")),name)
        require(name+" "+p["rev"]+" pinned commit matched, no tracked changes" in record,name)
    raw=gzip.decompress((HERE/"imported.sha256.gz").read_bytes())
    d=sha256(raw).hexdigest()
    require(d=="f3145a2ae2704bd3280b6c37599fd041230dd6245fd55bb03e26d9a944812d6e",d)
    listing=parse_manifest(raw)
    log=read(HERE/"verifyimports.log")
    require(len(listing)==14132 and d in log and "listed 14132 local byte matches 14132 bytes 2744914008" in log,
            "external cache inventory")
    groups=Counter()
    for f in listing:
        m=re.fullmatch(r"\.lake/packages/([^/]+)/\.lake/build/lib/lean/(.*)\.(ir|olean|olean\.private|olean\.server)",f)
        require(m,f)
        groups[m[1]]+=1
    require(set(groups)==set(names)-{"Cli"} and groups["mathlib"]==12952,groups)
    require(digest(HERE/"checker.sha256")==
            "2cd80cf30e8546a60108c0ead762f907a7a43e3cfc75dd9aa338d442c238a108","checker source list")
    print("Dependency records: 9 pinned repositories, 14132 external build artifacts in the comparison")


def actual_leaf():
    # Check the link from the example to its original place, including
    # skipping one *entire* subtree at a841.select 1. Source layout only.
    lib=FORMAL/"Hepta"
    block=(lib/"Dual06Part0018.lean").read_text().split("theorem goal0049x12 : ",1)[1]
    typ,block=block.split(" :=\n",1)
    require(typ=="Closed 6 ⟨-90112,90112⟩ [(a841.select 3).hi,(a1355.select 6).lo,(a1355.select 5).hi]",
            "example prefix")
    first="  Tree.sound ((.fork (a841.select 1)\n"
    require(block.startswith(first),"example first split")
    left=block[len(first):]
    require(left[0]=="(","first subtree")
    depth=0
    for i,char in enumerate(left):
        if char=="(":depth+=1
        elif char==")":depth-=1
        if depth==0:break
    right=left[i+1:].lstrip()
    code="1265491711099044678199455785657506026741094505475882837095131111427"
    require(right.startswith("(.fork (a841.select 4)\n(stop "+code+")\n"),"original leaf")
    s=(HERE/"ActualLeaf.lean").read_text()
    t=(CK/"dual/Mini.lean").read_text()
    pattern="[(a841.select4).lo,(a841.select1).hi,(a841.select3).hi,(a1355.select6).lo,(a1355.select5).hi]"
    for text in (s,t):
        require(code in text and pattern in "".join(text.split()),"example signs")
    for n in [2,3]:
        table=(lib/f"Dual06Clauses{n:02d}.lean").read_text()
        key="a841" if n==2 else "a1355"
        target=next(l for l in table.splitlines() if l.startswith("def "+key+" :"))
        require("".join(target.split()) in "".join(t.split()),"example scripts")
    names=["Hepta.Offset.Dual.ReviewLeaf."+x for x in ["original","changed","rejects_change","original_closes"]]
    require(proof.read_reports(read(HERE/"actual-leaf.log"))=={n:proof.STANDARD for n in names},"example proofs")
    require(digest(HERE/"ActualLeaf.lean")=="80c1ca7978502c72207c7a10257eeda6b15ab2c4b5df2cc624ed4a7ac4622a12",
            "supplementary sample")
    print("Located the example with five signs in Dual06Part0018, matched both scripts")
    check_rows(read(HERE/"leafrows.log"), (HERE/"角带六样例.md").read_text(encoding="utf-8"))
    require(digest(HERE/"LeafRows.lean")=="e07f89586331aefee7bf78941772bba3f8d1f7acb3b6f34e0fd034c3c761e425",
            "intermediate rows")
    print("Sample: verified reports and reproduced 50 endpoint entries, 30 combined entries and 6 bounds")


def check_rows(log,document):
    names=["endpoint_readback","original_readback","changed_readback","original_bounds",
           "changed_bounds","test_both","original_closes"]
    require(proof.read_reports(log)=={"Hepta.Offset.Dual.ReviewInputs."+n:proof.STANDARD
                                      for n in names},"endpoint reports")
    for block in leaf_numbers.render():
        require(block in document,"sample arithmetic in document")

def local():
    for path,expected in [(CK/"sources.sha256",D1),(PRIMARY/"lean.sha256",D2),
                          (CK/"dual-sources.sha256",D3)]:
        require(digest(path)==expected,path)
    manifest=parse_manifest((CK/"sources.sha256").read_bytes())
    require(len(manifest)==4511,"incomplete project")
    files=parse_manifest((PRIMARY/"lean.sha256").read_bytes())
    expected={n:h for n,h in manifest.items() if n.endswith(".lean") and n!="CheckOffset.lean"}
    require(expected==files and len(files)==4505,"formal inventory")
    for n,h in manifest.items():
        if not n.startswith("Hepta/"):require(digest(FORMAL/n)==h,n)
    derived=parse_manifest((CK/"dual-sources.sha256").read_bytes())
    require(len(derived)==2306,"generated inventory")
    for n,h in derived.items():
        if n.endswith(".json"):require(digest(CK/"dual"/Path(n).name)==h,n)
        else:require(files[n]==h,n)
    nodes,empty,stats=graph_from_files(manifest)
    require(len(nodes)+8==len(manifest),"source coverage")
    coverage(nodes,empty)
    early_counts()
    angular_tables(read(HERE/"angles42.log"))
    counted_tables(read(HERE/"proof-tables.log"),read(HERE/"table-paths.log"))
    check_refs.check()
    print("Checked 306 chapter references in 214 source modules, 284 public names and one private example")
    rank_records(read(HERE/"rank28.log"),read(HERE/"rank42.log"))
    dependency_records()
    auditor_files()
    actual_leaf()
    apple={"goal":read(CK/"final-goal.log"),"audit":read(ROOT/"logs/lean-audit.log"),
           "trace":read(CK/"final-trace.log"),"similar":read(CK/"final-similar.log")}
    for name,log in apple.items():require(read(PRIMARY/f"top-{name}.log")==log,name)
    reports(**apple)
    print("First Lake project on Linux and Apple agree on goal, 665 reports, trace and similarity")
    statement(read(HERE/"statement-apple.log"))
    regions(read(HERE/"regions-apple.log"))
    check_join(read(HERE/"join-apple.log"))
    check_paths(read(HERE/"paths-apple.log"))
    print("The independent target and abstracted join match their expected reports")
    match_joins(read(HERE/"comparison-apple.log"))
    run=read(HERE/"review-apple.log")
    for tag in ["sources","scope","version","build","goal","audit","similar","trace","mini","statement",
                "regions","paths","join","axioms","leaf","top","compare-base",*["compare-"+str(k) for k in range(22)],
                "final-sources"]:
        require(run.count(" "+tag+" exit 0 elapsed ")==1,"Apple check "+tag)
    require("Completed "+TARGET in run and "No fresh branch replay requested" in run,"Apple run")
    check_graph(read(HERE/"axioms-apple.log"),nodes,empty,apple["trace"])
    check_trees(read(HERE/"leaf-apple.log"),stats)
    return files,apple,nodes


def branch(log,n,fresh=True):
    """Match either replay_branches.py or a direct, independently timed replay."""
    lines=log.splitlines()
    summary=f"replaying {n}"+(" with --fresh" if fresh else "")
    if len(lines)==2:
        require(lines[0]==summary,n+" replay mode")
        timed=timing_line(lines[1])
        require(timed is not None,n+" completion")
        return float(timed[1])
    require(len(lines)==3 and lines[1]==summary,n+" replay format")
    command="leanchecker -v "+("--fresh " if fresh else "")+n
    require(lines[0].split(" ",1)[-1]==command,n+" command")
    end=re.fullmatch(r"(\S+) end "+re.escape(n)+r" seconds (\d+(?:\.\d+)?) exit 0",lines[2])
    require(end is not None,n+" completion")
    return float(end[2])


def timing_line(line):
    return re.fullmatch(r"(\d+(?:\.\d+)?) elapsed, (\d+(?:\.\d+)?) user, (\d+) KiB RSS, exit 0",line)


def batch(summary,reports,top=False):
    """Match each begin/end pair against the actual child log."""
    lines=summary.splitlines()
    if lines and timing_line(lines[-1]):lines.pop()
    require(lines and len(reports)>0 and lines[-1].split(" ",1)[-1]=="successful "+str(len(reports)),
            "batch completion")
    starts=set()
    finishes=set()
    times={}
    for line in lines[:-1]:
        fields=line.split()
        require(len(fields) in (3,7) and fields[2] in reports,line)
        _,action,n=fields[:3]
        child=reports[n].splitlines()
        require(len(child)==3,n)
        if action=="begin":
            require(len(fields)==3 and n not in starts,n+" batch start")
            starts.add(n)
        else:
            require(action=="end" and n in starts and n not in finishes and child[-1]==line,n+" batch end")
            finishes.add(n)
            times[n]=branch(reports[n],n,not top)
    require(starts==finishes==reports.keys(),"incomplete batch")
    return times


def replay_evidence(folder):
    groups={"A":[5,8,1,0,13,14,20],"B":[2,10,11,3,4,12],
            "C":[9,21,17,15,16,18,19],"7lake":[7]}
    base=branch(read(folder/"freshOffGoal.log"),BASE)
    times={SECTORS[6]:branch(read(folder/"fresh6.log"),SECTORS[6])}
    for group,indices in groups.items():
        require(re.fullmatch(r"All targets up-to-date \(\d+ jobs\)\.",
                             read(folder/f"rehash{group}.log").strip()),"precheck "+group)
        logs={SECTORS[i]:read(folder/"replay"/(SECTORS[i]+".log")) for i in indices}
        require(times.keys().isdisjoint(logs.keys()),"duplicate root")
        times.update(batch(read(folder/f"branches{group}.log"),logs))
    require(len(times)==22 and set(times)==set(SECTORS),"branch census")
    batch(read(folder/"branchesTop.log"),{TOP:read(folder/"replay"/(TOP+".log"))},top=True)
    expected={n+".log" for n in [*SECTORS,TOP] if n!=SECTORS[6]}
    require({p.name for p in (folder/"replay").glob("*.log")}==expected,"unexpected replay files")
    stages=[]
    for f in ["rebuildBase","rebuildFull"]:
        clocks=[m for line in read(folder/(f+".log")).splitlines() if (m:=timing_line(line))]
        require(len(clocks)==1,f)
        stages.append(clocks[0][1])
    shortest=min(times,key=times.get)
    longest=max(times,key=times.get)
    print("Recorded Linux build durations (s):",*stages)
    print(f"Fresh replay durations (s): base {base:.2f}, shortest sector {shortest} {times[shortest]:.2f}, "
          f"longest sector {longest} {times[longest]:.2f}")
    print("Matched 21 sector transcripts and the ordinary top replay to five batch reports. Sector 06 and base timed separately.")


def artifacts(folder,summary,names,expected=None):
    require("Module count with divergent binaries 0" in summary and
            "All listed products exist as separate files" in summary,"comparison")
    require((folder/"product-differences.txt").read_bytes()==b"",folder)
    ref=None
    for label in ["primary","clean"]:
        raw=gzip.decompress((folder/(label+".sha256.gz")).read_bytes())
        d=sha256(raw).hexdigest()
        require(f"{label} manifest digest {d} files {len(names)*5} bytes " in summary,label)
        if ref is not None:require(ref==raw,"binary inventory disagreement")
        ref=raw
        if expected:require(d==expected,d)
    suffixes=["olean","olean.private","olean.server","ir","ir.sig"]
    entries=parse_manifest(ref)
    want={n.replace(".","/")+"."+s for n in names for s in suffixes}
    require(set(entries)==want,"artifacts not matched to sources")
    for s in suffixes:require(f"{s} matched {len(names)} of {len(names)}" in summary,s)
    print(len(names),"independently built modules,",len(entries),"corresponding artifact hashes",d)
    return entries

def match_joins(log):
    check_join(log)
    require(digest(HERE/"JoinAudit.lean") in log,"join auditor digest")
    pairs=re.findall(r"^Matched (\S+) from (\S+) with Hepta including (\d+) declarations$",log,re.M)
    expect=[("Hepta.not_five_of_dual",BASE)]
    expect.extend((f"Hepta.Offset.Dual.S{i}.done",n) for i,n in enumerate(SECTORS))
    require([(x,y) for x,y,d in pairs]==expect,"missing or duplicate argument")
    require(pairs[0][-1]=="275900" and all(int(d)>0 for x,y,d in pairs),"argument closure size")
    print("All 23 argument closures matched between the narrow and full imports")

def remote(files,apple,nodes):
    l=LINUX
    inv=parse_manifest((l/"files.sha256").read_bytes())
    wanted={p.relative_to(l).as_posix() for p in l.rglob("*") if p.is_file()}
    require(set(inv)|{"files.sha256"}==wanted and "files.sha256" not in inv,"record file list")
    for n,h in inv.items():require(digest(l/n)==h,n)
    require((l/"goal/checker.sha256").read_bytes()==(HERE/"checker.sha256").read_bytes(),"checker source lists")
    require((l/"goal/auditors.sha256").read_bytes()==(HERE/"auditors.sha256").read_bytes(),"auditor lists")
    cfg=(l/"goal/project.sha256").read_bytes()
    require(cfg==(l/"goal/rebuild.sha256").read_bytes(),"project versions")
    require(parse_manifest(cfg)=={"lean-toolchain":digest(FORMAL/"lean-toolchain"),
                                 "lakefile.toml":digest(FORMAL/"lakefile.toml"),
                                 "lake-manifest.json":digest(HERE/"path-manifest.json")},"configuration")
    print("Linux evidence manifest checked",len(inv),"files")
    for name,log in apple.items():require(read(l/"goal"/f"clean-{name}.log")==log,name)
    check_join(read(l/"goal/clean-join.log"))
    joins=read(l/"goal/audit-join.log")
    match_joins(joins)
    narrow=lambda s: [row for row in s.splitlines() if row.startswith("Matched Hepta.")]
    require(narrow(joins)==narrow(read(HERE/"comparison-apple.log")),"cross-platform comparison counts")
    reference=read(HERE/"statement-apple.log")
    for name in ["statement-linux","clean-statement"]:
        s=read(l/"goal"/(name+".log"))
        statement(s)
        require(s.split("+ lean --run CompareStatement.lean\n")[-1]==
                reference.split("+ lean --run CompareStatement.lean\n")[-1],name)
    require(read(l/"goal/clean-paths.log")==read(HERE/"paths-apple.log"),"paths")
    require(read(l/"goal/clean-axioms.log")==read(HERE/"axioms-apple.log"),"axioms")
    require(read(l/"goal/clean-leaf.log")==read(HERE/"leaf-apple.log"),"leaf")
    require(read(l/"goal/clean-mini.log")==read(CK/"dual/mini.log"),"mini")
    require(read(l/"goal/clean-example.log")==read(HERE/"actual-leaf.log"),"actual leaf")
    require(read(l/"goal/clean-regions.log")==read(HERE/"regions-apple.log"),"regions")
    print("Fresh project rebuild agrees on target, audit, reference, trace, similarity, leaf counts and sample")
    stage1=read(l/"rebuildBase.log")
    stage2=read(l/"rebuildFull.log")
    bnames={n for n in nodes if not n.startswith("Hepta.Dual") and n!="Hepta"}
    for log,jobs,expected in [(stage1,11527,bnames|{"Hepta"}),(stage2,16097,set(nodes)-bnames)]:
        require(f"Build completed successfully ({jobs} jobs)." in log and "KiB RSS, exit 0" in log,jobs)
        built=re.findall(r"\bBuilt (Hepta(?:\.\w+)?) \(",log)
        require(Counter(built)==Counter(expected),(len(built),len(expected),sorted(set(built)^expected)[:6]))
    require("No .lake/build before this build" in stage1 and
            "No Dual .olean or source" in stage2,"initial project state")
    require(all(h in stage2 for h in [D2,D3,D4]),"cold build inputs")
    require(digest(l/"baseline.sha256")==D4,"baseline")
    baseline=parse_manifest((l/"baseline.sha256").read_bytes())
    require(len(baseline)==2218 and "Hepta.lean" in baseline,"old import list")
    for n in bnames:
        f=n.replace(".","/")+".lean"
        require(baseline[f]==files[f],n)
    require("SHA-256 of all regenerated Lean files and manifests matched." in read(l/"rederived.log") and
            "2306 goal/dual-sources.sha256" in read(l/"rederived-check.log"),"tree regeneration")
    base=artifacts(l/"goal/basecheck",read(l/"goal/base-compare.log"),bnames,
            "842c6660ce674b73ec74e0a8a43c7de6119abba022fef217b4bda0efc60509df")
    allfiles=artifacts(l/"goal/finalcheck",read(l/"goal/full-compare.log"),set(nodes),
            "a63f87ee096d5247cb9d404645b801546038593dca9f9309fb5675473562e90e")
    require(all(allfiles.get(name)==h for name,h in base.items()),"baseline products changed")
    replay_evidence(l)
    check_top=read(l/"goal/clean-top.log")
    require(set(check_top.splitlines())=={"replaying "+TOP,"replaying Hepta.VerifiedLines"},"ordinary replay")
    print("23 fresh branch replays plus ordinary top replay, matching the module coverage above")
    print("The join implication has a separate fresh replay. No monolithic fresh replay is claimed.")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--local-only",action="store_true",help="omit cold rebuild and branch replay evidence")
    a=p.parse_args()
    files,apple,nodes=local()
    if not a.local_only:
        remote(files,apple,nodes)
    print("All requested record checks passed. This is an archive check, not a new Lean run.")

if __name__=="__main__":main()
