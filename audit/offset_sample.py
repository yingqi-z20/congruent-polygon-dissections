"""Recompute six prescribed closed angle strips and compare their summaries."""
from pathlib import Path
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1] / 'oddsmall'
expected = (root / 'certificates/offset.log').read_text().splitlines()
if len(expected) != 128:
    raise ValueError('incomplete offset archive')
with tempfile.TemporaryDirectory() as folder:
    exe = Path(folder) / 'offset'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                    root/'verify_offset.cpp','-o',exe], check=True)
    for beta in range(2):
        for angle in (0,16,32):
            actual = subprocess.check_output([exe, str(beta), str(angle), str(angle+1)],
                                             text=True).splitlines()
            if actual != [expected[64*beta+angle]] or 'unresolved=0 ' not in actual[0]:
                raise ValueError((beta,angle,actual))
            print(actual[0], flush=True)
print('Six strips agree with the archive.')
