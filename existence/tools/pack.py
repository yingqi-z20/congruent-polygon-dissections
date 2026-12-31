#!/usr/bin/env python3
"""Build a reproducible ZIP containing the audit inputs and supporting materials."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from verify import BASE, CONFIG, PROJECT, ROOT, closure, inputs, require, source


def files_for_archive():
    modules, count, digest = inputs()
    log = PROJECT / "verification/linux.log"
    report = log.read_text(encoding="utf-8")
    require(f"{count} files, manifest SHA-256 {digest}" in report and
            "All requested checks passed" in report, "Run the audit on these sources first")
    paths = {source(m) for m in modules}
    paths.update(PROJECT / f for f in CONFIG)
    paths.update([PROJECT / "README.md", PROJECT / ".gitignore", Path(__file__).resolve(), log])
    for base in BASE.values():
        for name in ["lakefile.toml", "lean-toolchain", "lake-manifest.json", "LICENSE", "NOTICE"]:
            if (base / name).is_file():
                paths.add(base / name)
    # The README also links to two older constructions outside the audited closure.
    for entry in ["Poly.Coordinates", "Poly.HexStripPaired"]:
        paths.update(source(m) for m in closure(entry))
    paths.update(ROOT / "odd8/nine24" / f for f in
                 ["证明.md", "verify.py", "weights.txt", "routes.py", "descent.txt"])
    paths.update(ROOT / "families" / f for f in
                 ["整数化.md", "三倍边数的八份.md", "任意稠密平移群的实流.md", "整格坐标.md"])
    paths.update(ROOT / "integerization" / f for f in ["核验记录.md", "证明说明.md"])
    return paths, digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / "output/九边形与保向等分族-Lean-20261231.zip")
    dest = parser.parse_args().out.resolve()
    paths, digest = files_for_archive()
    content = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in sorted(paths)}
    content["SHA256SUMS.txt"] = "".join(f"{sha256(data).hexdigest()}  {name}\n"
                                        for name, data in content.items()).encode()
    dest.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(dest, "w") as z:
        for name, data in content.items():
            info = ZipInfo(name, date_time=(2026, 12, 31, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(dest) as z, TemporaryDirectory() as tmp:
        require(z.namelist() == list(content), "Archive list mismatch")
        require(all(z.read(n) == data for n, data in content.items()), "Archive content mismatch")
        z.extractall(tmp)
        result = subprocess.check_output(
            [sys.executable, "-B", "tools/verify.py", "--sources-only"],
            cwd=Path(tmp) / "existence", text=True)
        require(digest in result, "Extracted proof sources differ")
    checksum = sha256(dest.read_bytes()).hexdigest()
    dest.with_suffix(".zip.sha256").write_text(f"{checksum}  {dest.name}\n", encoding="utf-8")
    print(f"Verified {len(content)} files in {dest.name} ({dest.stat().st_size} bytes).\n{checksum}")


if __name__ == "__main__":
    main()
