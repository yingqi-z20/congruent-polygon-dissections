#!/usr/bin/env python3
"""Create the source manifest or the reproducible, cache-free source ZIP."""
import argparse
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
from verify import ROOT, PROJECT, MANIFEST, inputs, digests, check_manifest, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", action="store_true", help="update the manifest only")
    parser.add_argument("--out", type=Path, default=ROOT / "output/整数化引理-Lean-20261231.zip")
    args = parser.parse_args()
    _, _, files = inputs(poly=True)
    if args.manifest:
        book = digests(files)
        MANIFEST.write_text("".join(f"{h}  {n}\n" for n, h in book.items()), encoding="utf-8")
        print(f"Wrote {len(book)} source checksums.")
        return
    check_manifest(files, poly=True)
    files.update(PROJECT / n for n in [".gitignore", "README.md", "证明说明.md", "核验记录.md",
                                        "verification.log", "SOURCE.sha256"])
    files.update(ROOT / "families" / (n + ".md") for n in ("整数化", "整格坐标", "精确配平判据"))
    out = args.out.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    content = {f.relative_to(ROOT).as_posix(): f.read_bytes() for f in sorted(files)}
    with ZipFile(out, "w", compression=ZIP_DEFLATED) as z:
        for name, data in content.items():
            item = ZipInfo(name, date_time=(2026, 12, 31, 0, 0, 0))
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            z.writestr(item, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(out) as z:
        require(z.namelist() == list(content), "Archive list mismatch")
        require(all(z.read(n) == data for n, data in content.items()), "Archive bytes mismatch")
    digest = sha256(out.read_bytes()).hexdigest()
    out.with_suffix(out.suffix + ".sha256").write_text(f"{digest}  {out.name}\n", encoding="utf-8")
    print(f"Verified {len(content)} files in {out.name} ({out.stat().st_size} bytes).\n{digest}")


if __name__ == "__main__":
    main()
