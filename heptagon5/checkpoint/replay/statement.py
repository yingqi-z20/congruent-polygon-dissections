"""From formal/ after building Hepta: lake env python3 -B ../checkpoint/replay/statement.py

Check the type against a reference compiled with only Mathlib and Lean on its
search path. The main project and the reference are loaded separately.
"""
from pathlib import Path
import hashlib
import os
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent

def invoke(work,search,*cmd):
    print("+"," ".join(cmd),flush=True)
    env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,search)),LEAN_NUM_THREADS="1")
    subprocess.run(cmd,env=env,cwd=work,check=True)

def main():
    formal=Path.cwd().resolve()
    base=formal/".lake/build/lib/lean"
    paths=[Path(s).resolve() for s in os.environ["LEAN_PATH"].split(os.pathsep) if s]
    if paths.count(base)!=1 or not (base/"Hepta.olean").is_file():
        raise RuntimeError("Run under lake env from formal/ after building Hepta")
    restricted=[x for x in paths if x!=base]
    with tempfile.TemporaryDirectory() as d:
        root=Path(d).resolve()
        for name in ["AuditStatement.lean","CompareStatement.lean"]:
            data=(HERE/name).read_bytes()
            print(name,hashlib.sha256(data).hexdigest(),flush=True)
            (root/name).write_bytes(data)
        invoke(root,restricted,"lean","--version")
        invoke(root,restricted,"lean","-o","AuditStatement.olean","AuditStatement.lean")
        invoke(root,[root,*paths],"lean","--run","CompareStatement.lean")

if __name__=="__main__":main()
