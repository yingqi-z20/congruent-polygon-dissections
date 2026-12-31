"""Reproduce the additional 71-module audit after building Poly and Rounding.

Run from existence/ with lake env python3 -B ../audit/subset31.py
This samples six chunks. To check the actual final theorem use the full
tools/verify.py --replay command documented in existence/README.md.
"""
import os
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT/'existence'
sys.path.insert(0, str(PROJECT/'tools'))
import verify

ENTRIES = """DirectParent Nine.Assemble Nine.Center Nine.Descent Nine.Pair Nine.Path
Nine.Weights Nine.RecordInventory Nine.CoverSum Nine.RecordSums
Nine.Data.Chunks.src0 Nine.Data.Chunks.src17 Nine.Data.Chunks.tgt0
Nine.Data.Chunks.tgt204 Nine.Data.Cells.cell0 Nine.Data.Cells.cell41""".split()


def main():
    graph, count, digest = verify.inputs()
    signature = f'{count} files, manifest SHA-256 {digest}'
    verify.require(signature in (PROJECT/'verification/linux.log').read_text(), 'Different sources')
    print(signature, flush=True)
    names = ['Existence.' + x for x in ENTRIES]
    selected = {m for name in names for m in verify.closure(name) if m.startswith('Existence')}
    verify.require(len(selected) == 71, 'Check import closure')
    subgraph = {m: graph[m] & selected for m in sorted(selected)}
    original = (PROJECT/'Audit.lean').read_text()
    code = ''.join('import '+m+'\n' for m in names) + '\nopen Set Hepta Poly Existence\n\n'
    code += original[original.index('example {n k'):original.index('#print axioms Poly.')]
    code += original[original.index('#print axioms Existence.'):].replace(
        '#print axioms Existence.exact_parent_direct',
        '#print axioms Existence.exact_parent_direct\n#print axioms Existence.Nine.assemble')
    paths = [Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    with tempfile.TemporaryDirectory() as folder:
        build = Path(folder).resolve()
        entry = build/'Subset.lean'
        entry.write_text(code)
        paths = [build] + [p for p in paths if p != (PROJECT/'.lake/build/lib/lean').resolve()]
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str, paths)))
        verify.compile_sources(subgraph, build, env, 2)
        verify.run('lean', '-j1', '-s', '65536', '-DwarningAsError=true', entry, env=env)
        verify.require(digest == verify.inputs()[2], 'Sources changed')


if __name__ == '__main__':
    main()
