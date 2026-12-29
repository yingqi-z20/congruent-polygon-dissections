"""正三十边形二十六等分的路径核验。"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from centerroutes import check

if __name__ == "__main__":
    check(3)
