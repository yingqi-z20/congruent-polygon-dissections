"""Compare regenerated sources, manifests and the two recorded runs.
Requires both the main and the tight source bundles alongside this file.
Logs and digests are evidence of a run only. Use thin/check.py for new Lean checks.
The argument can be a fresh directory filled by thin/rebuild.py.
"""
import argparse
from collections import Counter
import csv
import gzip
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[2]
FORMAL=ROOT/"formal"
OFF=ROOT/"experiments/offset"
ALT=OFF/"thin"
AX="[propext, Classical.choice, Quot.sound]"
def require(test,message):
    if not test:
        raise ValueError(message)

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def runs(name,expected):
    log=(ALT/name).read_text()
    pending={}
    done={}
    times={}
    for line in log.splitlines():
        require(not re.search(r"error:|Traceback|exception:|uses 'sorry'|declaration uses .sorry.",line),line)
        parts=line.split()
        if len(parts)!=4:continue
        _,word,item,arg=parts
        if word=="checking":
            require(item not in pending and item not in done and expected.get(item)==arg,line)
            pending[item]=arg
        if word=="checked" and item in expected:
            require(item in pending,line)
            times[item]=float(arg)
            done[item]=pending.pop(item)
    require(not pending and done==expected,(name, list(set(expected)-set(done))[:5]))
    print(name,"matches",len(done),"source digests with completed Lean checks")
    return log,times

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("dest",type=Path)
    p.add_argument("--pilot",action="store_true",help="only the two core runs and sector 6 for logs")
    a=p.parse_args()
    dst=a.dest.resolve()/"Hepta"
    spec=importlib.util.spec_from_file_location("thinvariant",ALT/"check.py")
    script=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    with TemporaryDirectory() as work:
        d=Path(work)
        script.core(FORMAL,d)
        core={p.stem:digest(p) for p in d.glob("*.lean")}
        require(set(core)==set(script.STEPS+["OffGoal"]) and len(core)==8, "wrong core")
        for f in core:
            path=dst/(f+".lean")
            if path.exists():require(digest(path)==core[f],path)
    for name in ["core-apple.log","core.log"]:
        log,_=runs(name,core)
        require("upstream 2209" in log and "Lean (version 4.37.1" in log,name)
    want={}
    reports=(ALT/"generate.log").read_text()+"\n"+(Path(__file__).with_name("pilot6.log")).read_text()
    raw={int(i):t for i,t in re.findall(r"^raw (\d+) [a-f0-9]{64} to ([a-f0-9]{64})$",reports,re.M)}
    require(set(raw)==set(range(22)),"search output hashes")
    for s in range(22):
        body=gzip.decompress((ALT/"trees"/f"tree{s:02d}.txt.gz").read_bytes())
        require(sha256(body).hexdigest()==raw[s],s)
    print("All 22 decompressed trees match the search output hashes")
    for line in (ALT/"short.sha256").read_text().splitlines():
        h,n=line.split("  ")
        require(Path(n).parent==Path("Hepta") and n not in want,n)
        require(digest(dst/Path(n).name)==h,n)
        want[n]=h
    require(len(want)==2051,"unexpected manifest length")
    sectors={}
    for i in range(22):
        manifest=json.loads((dst/f"list{i:02d}.json").read_text())
        require(manifest["s"]==i,i)
        for n,*_ in manifest["data"]:
            require(n.startswith(f"Dual{i:02d}") and n not in sectors,n)
            sectors[n]=want[f"Hepta/{n}.lean"]
    require(len(sectors)==2029 and len([k for k in sectors if k.endswith("Join")])==22,len(sectors))
    print("Matched 2029 generated Lean files and 22 sector manifests")
    counts=subprocess.check_output([sys.executable,"-B",str(OFF/"count_dual.py"),
                "--trees",str(ALT/"trees"),"--lists",str(dst)])
    require(counts==(ALT/"counts.csv").read_bytes(),"sector counts mismatch")
    stat=list(csv.DictReader(counts.decode().splitlines()))
    before=list(csv.DictReader((ROOT/"checkpoint/dual/counts.csv").read_text().splitlines()))
    require(len(stat)==len(before)==23,"unexpected count table")
    require(int(stat[-1]["leaves"])==1362753,"wrong leaf total")
    for key in ["leaves","rays","terms"]:
        x,y=(int(b[-1][key]) for b in (before,stat))
        print(key,x,"to",y,f"({(x-y)*100/x:.3f}% fewer)")
    observed=Counter()
    def batch(name, group,top):
        pack={n:h for n,h in sectors.items() if int(n[4:6]) in group}
        sz=len(pack)
        if top:pack["DualAll"]=digest(FORMAL/"Hepta/DualAll.lean")
        log,t=runs(name,pack)
        require(f"checked sectors {group} {sz}" in log,name)
        require(f"'Hepta.Offset.Model.tight_y' depends on axioms: {AX}" in log,name)
        for s in group:
            require(f"'Hepta.Offset.Dual.S{s}.done' depends on axioms: {AX}" in log,name)
            observed[s]+=1
        if top:
            for msg in ["checked full goal","Hepta.not_five : ¬Hepta.Five 7",
                        f"'Hepta.not_five' depends on axioms: {AX}","KiB RSS, exit 0",
                        "Hepta.not_five_of_dual Hepta.Offset.Dual.all_closed"]:
                require(msg in log,msg)
        print(name,"sum of per-module elapsed seconds, parallel jobs overlap",round(sum(t.values()),2))
    batch("s6.log",[6],False)
    if a.pilot:
        print("Pilot only. The other recorded Lean checks and the top were not tested.")
        return
    batch("rest.log",[i for i in range(22) if i!=6],True)
    require(observed==Counter(range(22)),"sector coverage")
    print("All sectors and the expanded goal have the three standard axiom reports")
    print("This script inspects archived checks and file identities. It does not itself run Lean.")

if __name__=="__main__":
    main()
