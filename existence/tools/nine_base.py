"""Shared exact arithmetic and chamber construction for the (9,24) certificates.
Mirrors odd8/nine24/verify.py (manuscript checker) exactly."""
import sys, importlib.util, pathlib
ROOT = pathlib.Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("v924", ROOT / "odd8/nine24/verify.py")
v = importlib.util.module_from_spec(spec); spec.loader.exec_module(v)

def load():
    polys = v.chambers()
    rows = [list(map(int, r.split())) for r in (ROOT / "odd8/nine24/weights.txt").read_text().splitlines()]
    return polys, rows
