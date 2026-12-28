"""Compare the project import artifacts of two separately built Lean trees.

Run with Python 3.10 or later, e.g.
    python3 compare_products.py first/formal second/formal --out comparisons
Use a new directory. Outputs are for comparison, never proof inputs.
The Linux runs used the same version of Lean and the same machine.
Binary identity across machines or separate builds is not a Lean requirement.
"""
from collections import Counter
import argparse
import gzip
from hashlib import sha256
from pathlib import Path
import sys

EXTENSIONS=("olean","olean.private","olean.server","ir","ir.sig")
BASE=Path(".lake/build/lib/lean")

def digest(p):
    h=sha256()
    with p.open("rb") as f:
        for v in iter(lambda:f.read(2**20),b""):
            h.update(v)
    return h.hexdigest()

def modules(root,base):
    def wanted(p):
        return not base or not p.stem.startswith("Dual")
    xs=[p.relative_to(root) for p in sorted((root/"Hepta").glob("*.lean")) if wanted(p)]
    return xs if base else [Path("Hepta.lean")]+xs

def run():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("first",type=Path)
    p.add_argument("second",type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--base",action="store_true",help="compare pre-Dual submodules, skip Hepta.lean")
    a=p.parse_args()
    dirs=[a.first.resolve(),a.second.resolve()]
    if dirs[0]==dirs[1]:p.error("same directory")
    src=modules(dirs[0],a.base)
    if src!=modules(dirs[1],a.base) or not src:p.error("different or empty module lists")
    a.out.mkdir(parents=True,exist_ok=False)
    reports=[[],[]]
    counts=Counter()
    mismatch=Counter()
    nbytes=[0,0]
    different=set()
    for s in src:
        h=[digest(r/s) for r in dirs]
        if h[0]!=h[1]:raise ValueError(f"different source {s}")
        for ext in EXTENSIONS:
            q=s.with_suffix("."+ext)
            paths=[r/BASE/q for r in dirs]
            if paths[0].samefile(paths[1]) or any(f.is_symlink() for f in paths):
                raise ValueError(f"shared artifact {q}")
            for i,f in enumerate(paths):
                reports[i].append(f"{digest(f)}  {q.as_posix()}\n")
                nbytes[i]+=f.stat().st_size
            counts[ext]+=1
            if reports[0][-1]!=reports[1][-1]:
                mismatch[ext]+=1
                different.add(str(s))
    print("Sources matched",len(src),"excluding Dual and Hepta.lean" if a.base else "including Hepta.lean")
    print("All listed products exist as separate files")
    print("Module count with divergent binaries",len(different))
    if different:print("First differing modules",*sorted(different)[:10])
    (a.out/"product-differences.txt").write_text("".join(k+"\n" for k in sorted(different)))
    for i,label in enumerate(("primary","clean")):
        content="".join(reports[i]).encode()
        (a.out/(label+".sha256.gz")).write_bytes(gzip.compress(content,compresslevel=6,mtime=0))
        print(label,"manifest digest",sha256(content).hexdigest(),"files",len(reports[i]),"bytes",nbytes[i])
    for k in EXTENSIONS:print(k,"matched",counts[k]-mismatch[k],"of",counts[k])
    print("Artifact comparison only. Check the proof using Lean.")

if __name__=="__main__":run()
