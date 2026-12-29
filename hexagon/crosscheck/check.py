"""从压缩文本重放五份证书，另用独立的路径检查。"""
from pathlib import Path
import lzma
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def verify():
    if not __debug__:
        raise RuntimeError("复核须打开断言")
    with TemporaryDirectory(prefix="flows-") as folder:
        directory = Path(folder)
        with (directory/"angles.inc").open("wb") as f:
            subprocess.run([sys.executable,"-B",HERE/"angles.py"], check=True, stdout=f)
        exe = directory/"verify"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",
                        "-I",directory,HERE/"replay.cpp","-o",exe], check=True)
        for n, name in [(10,"ten16"),(15,"fifteen16"),(30,"thirty26")]:
            src = HERE.parent/name
            command = [exe, str(n)] + ([] if n==10 else [src/"cycles.txt"])
            with lzma.open(src/"mesh.txt.xz","rb") as data, subprocess.Popen(
                    command, stdin=subprocess.PIPE,cwd=directory) as child:
                with child.stdin as pipe:
                    shutil.copyfileobj(data,pipe,1024*1024)
                if child.wait():
                    raise RuntimeError(f"证书复核失败，边数为 {n}")
        with (directory/"angles.inc").open("wb") as f:
            subprocess.run([sys.executable,"-B",HERE/"angles.py","20"], check=True, stdout=f)
        exe = directory/"verify20"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",
                        "-I",directory,HERE/"replay20.cpp","-o",exe], check=True)
        for count in (18, 28):
            with lzma.open(HERE.parent/f"ten{count}/mesh.txt.xz","rb") as data, subprocess.Popen(
                    [exe,str(count)], stdin=subprocess.PIPE,cwd=directory) as child:
                with child.stdin as pipe:
                    shutil.copyfileobj(data,pipe,1024*1024)
                if child.wait():
                    raise RuntimeError(f"正十边形 {count} 等分核验失败")
    for name in ("routes.py","routes20.py"):
        subprocess.run([sys.executable,"-B",HERE/name],check=True)


if __name__=="__main__":
    verify()
