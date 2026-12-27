"""Read the labelled n,k cells of Tang's SVG without copying the artwork."""
import argparse
import hashlib
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree as ET


def read_table(path):
    raw = Path(path).read_bytes()
    root = ET.fromstring(raw)
    cells = {}
    for elem in root.iter():
        if "data-n" in elem.attrib and "data-k" in elem.attrib:
            n, k = (int(elem.attrib["data-" + key]) for key in "nk")
            ref = elem.attrib.get("{http://www.w3.org/1999/xlink}href", elem.attrib.get("href"))
            if n >= 3 and n <= 30 and k <= 30:
                if (n, k) in cells or not ref or ref[1:] not in ("yes", "no", "special", "unknown"):
                    raise ValueError((n,k,ref))
                cells[n, k] = ref[1:]
    if set(cells) != {(n,k) for n in range(3,31) for k in range(1,31)}:
        raise ValueError("The expected 28 x 30 range is incomplete")
    print("Git blob", hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest())
    print(Counter(cells.values()))
    return cells


def main():
    p = argparse.ArgumentParser()
    p.add_argument("svg")
    p.add_argument("out")
    args = p.parse_args()
    cells = read_table(args.svg)
    content = "n,k,status\n" + "".join(f"{n},{k},{v}\n" for (n,k),v in sorted(cells.items()))
    Path(args.out).write_text(content,encoding='utf-8')


if __name__ == "__main__":
    main()
