"""正三十边形二十六等分的实流证书，Python 3.10 以上标准库。"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from packedflow import verify

if __name__ == "__main__":
    verify(HERE)
