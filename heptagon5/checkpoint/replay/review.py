"""Re-run checks for the original proof, optionally from existing Lake products.

    python3 -B checkpoint/replay/review.py /path/to/new/report
    python3 -B checkpoint/replay/review.py /path/to/new/report --no-build
    python3 -B checkpoint/replay/review.py /path/to/new/report --no-build --compare-branches
    python3 -B checkpoint/replay/review.py /path/to/new/report --no-build --fresh-branches

The directory must not exist. The script invokes Lean from formal/ and leaves
new logs separate from the archive. Run "lake exe cache get" in formal/ first
if a Mathlib installation and its caches are missing. Python 3.10+.
"""
import argparse
from datetime import datetime, timezone
import os
from pathlib import Path
import shlex
import subprocess
import sys
import time
import check_record as rec

def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("report",type=Path,help="new directory for this run")
    p.add_argument("--no-build",action="store_true",help="require existing up-to-date build products")
    p.add_argument("--compare-branches",action="store_true",help="also compare all 23 branch closures")
    p.add_argument("--fresh-branches",action="store_true",
                   help="very expensive. Implies --compare-branches. Uses Lean's own kernel")
    p.add_argument("--jobs",type=int,default=1,help="concurrent --fresh replays (default 1)")
    a=p.parse_args()
    if a.jobs<1 or (a.jobs!=1 and not a.fresh_branches):
        p.error("--jobs is a positive number for --fresh-branches")
    work=a.report.resolve()
    work.mkdir(exist_ok=False,parents=True)
    env=os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS","1")
    py=[sys.executable,"-B"]
    ck="../checkpoint/"
    here=ck+"replay/"
    log=work/"run.log"
    def record(*row):
        msg=" ".join(map(str,[now(),*row]))
        print(msg,flush=True)
        with log.open("a") as f:f.write(msg+"\n")
    def run(file,*cmd,small=True):
        target=work/(file+".log")
        record(file,"+",shlex.join(cmd))
        start=time.monotonic()
        with target.open("xb") as out:
            child=subprocess.run(cmd,cwd=rec.FORMAL,env=env,stdout=out,stderr=subprocess.STDOUT)
        record(file,"exit",child.returncode,"elapsed",round(time.monotonic()-start,2))
        if child.returncode:raise SystemExit("Check "+str(target))
        return rec.read(target) if small else None
    def lean(file,*args):
        return run(file,"lake","env","lean",*args)

    record("LEAN_NUM_THREADS",env["LEAN_NUM_THREADS"])
    run("sources",*py,ck+"verify_proof.py","--sources-only")
    run("scope",*py,ck+"check_scope.py")
    lean("version","--version")
    flags=["--no-build"] if a.no_build else ["--no-cache"]
    run("build","lake",*flags,"--rehash","--fail-fast","build","Hepta",small=False)
    goal=lean("goal","GoalCheck.lean")
    audit=lean("audit","Audit.lean")
    similar=lean("similar",ck+"Similar.lean")
    trace=lean("trace","--run",ck+"TraceProof.lean","--modules")
    rec.reports(goal,audit,trace,similar)
    record("Verified target, 665 reports, dependency trace and similarity")
    mini=lean("mini",ck+"dual/Mini.lean")
    rec.require("Hepta.Offset.Dual.Example.real_leaf" in rec.proof.read_reports(mini),"leaf example")
    spec=run("statement","lake","env",*py,here+"statement.py")
    rec.statement(spec)
    rec.regions(lean("regions",here+"Regions.lean"))
    rec.check_paths(lean("paths","--run",here+"Paths.lean"))
    join=lean("join","--run",here+"JoinAudit.lean")
    rec.check_join(join)
    graph=lean("axioms","--run",here+"AxiomAudit.lean","--graph")
    leaf=lean("leaf","--run",here+"LeafAudit.lean")
    man=rec.parse_manifest((rec.CK/"sources.sha256").read_bytes())
    nodes,empty,stats=rec.graph_from_files(man)
    rec.coverage(nodes,empty)
    rec.early_counts()
    rec.check_graph(graph,nodes,empty,trace)
    rec.check_trees(leaf,stats)
    s=run("top","lake","env","leanchecker","-v",rec.TOP,"Hepta.VerifiedLines")
    rec.require(sorted(s.splitlines())==sorted(["replaying "+rec.TOP,"replaying Hepta.VerifiedLines"]),
                "top replay")
    record("Verified independent statement, join, axiom signatures, imports, leaf census and top replay")
    if a.compare_branches or a.fresh_branches:
        comparisons=[rec.digest(rec.HERE/"JoinAudit.lean"),join]
        for item in ["base",*map(str,range(22))]:
            name="compare-"+item
            s=lean(name,"--run",here+"JoinAudit.lean",item)
            comparisons.append(s)
        combined="\n".join(comparisons)
        rec.match_joins(combined)
        (work/"comparison.log").write_text(combined)
        record("Matched the 23 narrower imports")
    if a.fresh_branches:
        run("fresh","lake","env",*py,ck+"replay_branches.py","--logs",str(work/"branches"),
            "--jobs",str(a.jobs),small=False)
        for n in [rec.BASE,*rec.SECTORS,rec.TOP]:
            rec.branch(rec.read(work/"branches"/(n+".log")),n,n!=rec.TOP)
        record("23 fresh replays, plus ordinary replay of DualAll")
    else:
        record("No fresh branch replay requested")
    run("final-sources",*py,ck+"verify_proof.py","--sources-only")
    record("Completed",rec.TARGET)

if __name__=="__main__":main()
