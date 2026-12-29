"""Build the local single-problem archive. No uploads or external files needed."""

import argparse
import hashlib
from pathlib import Path
import posixpath
import re
import unicodedata
from urllib.parse import unquote
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[1]
INTRO = """# 正九边形全等五分 · 阶段记录

**未解。** 先读[阶段结论](five/nine/README.md)和[复核说明](five/nine/复核.md)。正例方面可直接查看[条带构造](five/nine/positive/条带构造.md)、[局部拼块](five/nine/positive/局部拼块.md)和[搜索记录](five/nine/positive/搜索记录.md)。

每份为有限个非退化闭多边形的并，允许不连通和有孔。每份作为整体作一次等距变换，允许反射。五份内部两两不交，并集须恰为闭正九边形。

在解压根目录可先用 Python 标准库运行以下两条命令，保留断言。

~~~sh
python3 -B five/nine/replay.py logs basic search
python3 -B five/nine/replay.py --help
~~~

这个资料包收录本题源码、证书、复算记录与直接引用的四篇基础材料。全文项目的其他题目、索引网页和间接参考不在包内，相应链接在包中显示为项目路径。没有收录临时环境或求解器工作目录。SHA256SUMS.txt 给出各文件的校验和。
"""
FOUNDATIONS = (
    "oddsmall/orientation.zh.md",
    "oddsmall/center.zh.md",
    "pent6/直径.md",
    "five/prime/位移.md",
)
PREFIX = "nonagon-five/"
TITLE = "正九边形五等分-阶段记录.zip"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def files():
    data = {"README.md": INTRO.encode()}
    for p in [*(ROOT / f for f in FOUNDATIONS), *BASE.rglob("*")]:
        rel = p.relative_to(ROOT)
        if (
            not p.is_file()
            or p.is_symlink()
            or any(s.startswith(".") or s == "__pycache__" for s in rel.parts)
        ):
            continue
        if p.suffix not in {".py", ".md", ".cpp", ".hpp", ".txt", ".gz", ".json"}:
            raise ValueError(f"Unexpected file {p}")
        key = unicodedata.normalize("NFC", rel.as_posix())
        assert key not in data
        data[key] = p.read_bytes()
    assert all(name in data for name in FOUNDATIONS)
    for item in (
        "mixed/sector18.json.gz",
        "positive/search_status.json.gz",
        "positive/search_counts.txt",
        "复核.md",
        "positive/搜索记录.md",
    ):
        assert "five/nine/" + item in data

    def rewrite(match):
        label, target = match.groups()
        local = unquote(target.split("#", 1)[0])
        if not local or ":" in local:
            return match.group()
        dest = posixpath.normpath(posixpath.join(posixpath.dirname(name), local))
        if dest in data:
            return match.group()
        if name not in FOUNDATIONS and dest != "题表.html":
            raise ValueError(f"{name} -> {dest}")
        return f"{label}（完整项目中的 {dest}）"

    for name in sorted(data):
        if not name.endswith(".md"):
            continue
        s = data[name].decode()
        assert "<!-- TILT_RESULTS -->" not in s
        # Only rewrite navigation in ordinary prose. In particular,
        # [coefficient](function) in display mathematics is not a link.
        parts = re.split(r"(\$\$.*?\$\$)", s, flags=re.S)
        for i in range(0, len(parts), 2):
            parts[i] = re.sub(r"\[([^\[\]\n]+)\]\(([^()\[\]\n]+)\)", rewrite, parts[i])
        data[name] = "".join(parts).encode()
    data["SHA256SUMS.txt"] = "".join(
        f"{sha(v)}  {k}\n" for k, v in sorted(data.items())
    ).encode()
    return data


def main():
    if not __debug__:
        raise SystemExit("Assertions required")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=ROOT / "output" / TITLE)
    dest = p.parse_args().out
    data = files()
    dest.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(dest, "w") as out:
        for key, content in sorted(data.items()):
            info = ZipInfo(PREFIX + key, (2026, 12, 29, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            out.writestr(info, content, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(dest) as z:
        assert z.testzip() is None and len(z.namelist()) == len(data)
        for k, v in data.items():
            assert z.read(PREFIX + k) == v
    checksum = sha(dest.read_bytes())
    dest.with_suffix(".zip.sha256").write_text(f"{checksum}  {dest.name}\n")
    print(len(data), dest.stat().st_size, checksum, dest.name)


if __name__ == "__main__":
    main()
