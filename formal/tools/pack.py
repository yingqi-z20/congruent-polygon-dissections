#!/usr/bin/env python3
"""Build the portable source archive from this batch, without build outputs."""
import argparse
import hashlib
from pathlib import Path
import re
import zipfile

from verify import FORMAL, MANIFEST, ROOT, require, sources

NAME = "正多边形全等分割-Lean-20261230"
INTRO = """# 正多边形全等分割的 Lean 复核包

从 [证明索引](formal/README.md) 开始，复现步骤见[核验记录](formal/核验记录.md)。
请保留目录结构，在 formal 下运行命令。正式入口为 [Poly.lean](formal/Poly.lean)。
首次构建需要 Elan 及锁定的 Lean 和 Mathlib 依赖，包内没有预编译文件。

包内附有本批直接引用的原稿、坐标输入和七边形工程所需的 35 个模块。
原稿中指向完整研究目录的延伸阅读、实验程序或其他题目的链接可能只在完整目录中可用。
这些延伸资料不参与核心证明。外部已知结论的对照工程需另备，仅用于可选复核。
"""


def contents():
    selected = sources() | {MANIFEST, FORMAL / ".gitignore"}
    selected.add(ROOT / "hexagon/octagon.py")
    notes = sorted(FORMAL.glob("*.md"))
    selected.update(notes)
    selected.update((FORMAL / "tools").glob("*.py"))
    selected.update((FORMAL / "verification").glob("*.log"))
    selected.add(FORMAL / "verification/replay.sha256")
    for note in notes:
        for link in re.findall(r"\]\(([^)]+)\)", note.read_text(encoding="utf-8")):
            if "://" in link or link.startswith("#"):
                continue
            path = (FORMAL / link.split("#")[0]).resolve()
            require(path.is_relative_to(ROOT) and path.exists(), f"{note}: bad link {link}")
            if path.is_file():
                selected.add(path)
            else:
                selected.add(path / "README.md")
    for n in [10, 12]:
        for name in ["README.md", "polygons.txt", "check.py", "index.html"]:
            selected.add(ROOT / "concrete" / f"{n}-14" / name)
    files = {"README.md": INTRO.encode("utf-8")}
    for path in selected:
        rel = path.relative_to(ROOT)
        require(not path.is_symlink() and ".lake" not in rel.parts, str(rel))
        files[rel.as_posix()] = path.read_bytes()
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "output")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    path = args.output / (NAME + ".zip")
    files = contents()
    with zipfile.ZipFile(path, "w") as z:
        for rel, data in sorted(files.items()):
            item = zipfile.ZipInfo(NAME + "/" + rel, (2026, 12, 30, 0, 0, 0))
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            z.writestr(item, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(path) as z:
        require(len(z.infolist()) == len(files), "Missing files in archive")
        for rel, data in files.items():
            require(z.read(NAME + "/" + rel) == data, f"Archive mismatch: {rel}")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    path.with_suffix(".zip.sha256").write_text(f"{digest}  {path.name}\n", encoding="utf-8")
    print(f"{path.name}: {len(files)} files, {path.stat().st_size} bytes")
    print(digest)


if __name__ == "__main__":
    main()
