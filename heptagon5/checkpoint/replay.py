"""Run after lake build. From formal/ run lake env python3 ../checkpoint/replay.py
Replays each reachable project module against its direct environment.
Use leanchecker --fresh -v Hepta instead for a fresh replay of all dependencies.
"""
from pathlib import Path
import os, subprocess, sys, time, re, datetime
def log(*msg):
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'),*msg,flush=True)

def collect(name,order,seen):
    if name in seen:return
    seen.add(name)
    p=Path(name.replace('.','/')+'.lean')
    src=p.read_text()
    for item in re.findall(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Hepta\.\w+)",src):
        collect(item,order,seen)
    if name!='Hepta':order.append(name)
    else:
        # The root is just a list of imports. A bare prefix would select
        # even unrelated modules in the build directory.
        assert all(not row.strip() or row.strip()=='module' or row.startswith('public import ') for row in src.splitlines())

def main(args):
    mods=[];seen=set()
    for name in args or ['Hepta']:
        collect(name,mods,seen)
    log('modules',len(mods))
    size=int(os.environ.get('STEP','6'))
    for j in range(0,len(mods),size):
        batch=mods[j:j+size]
        log('batch',j,*batch)
        start=time.monotonic()
        p=subprocess.run(['leanchecker','-v',*batch],env=dict(os.environ,LEAN_NUM_THREADS='1'))
        log('elapsed',round(time.monotonic()-start,2),'exit',p.returncode)
        if p.returncode:sys.exit(1)
    log('verified',len(mods))

if __name__=='__main__':main(sys.argv[1:])

