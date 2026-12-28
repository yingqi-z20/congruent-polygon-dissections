"""Make and verify reproducible source or supplementary archives.
From the heptagon5 working tree, run e.g.
    python3 checkpoint/package_proof.py reviewed /path/to/proof.zip
    python3 checkpoint/package_proof.py verify /path/to/proof.zip
The "proof" alias includes the additional review records in this edition.
No project build products, executables, or dependencies are packed.
"""
from pathlib import Path, PurePosixPath
from hashlib import sha256
import argparse
import stat
import zipfile

ROOT = Path(__file__).resolve().parents[1]
CK = ROOT / "checkpoint"
FORMAL = ROOT / "formal"
EXP = ROOT / "experiments"
D = CK / "dual"
O = EXP / "offset"
INDEX = "CONTENTS.sha256"


def fail_if(bad, what):
    if bad:
        raise ValueError(str(what))


def files(kind):
    def required(folder, names):
        return [folder / n for n in names.split()]
    if kind in ("reviewed", "proof"):
        for row in (CK / "sources.sha256").read_text().splitlines():
            h, name = row.split("  ")
            p = FORMAL / name
            fail_if(sha256(p.read_bytes()).hexdigest() != h, p)
            yield p
        yield ROOT / "README.md"
        yield ROOT / "形式化证明导读.md"
        yield ROOT / "logs/lean-audit.log"
        yield from (p for p in sorted(CK.glob("*.md")) if "接续" not in p.name)
        # Small historical references linked by the mathematical notes.
        # None of these are used by Lake.
        yield from required(CK, "nohub-build.log reduce42.log")
        yield ROOT / "logs/offset.log"
        yield from required(ROOT / "oddsmall", """ap.zh.md center.zh.md check_identities.py
                cluster.zh.md corners.zh.md gap.zh.md large.zh.md m42.zh.md more.zh.md
                offset.zh.md orientation.zh.md span.zh.md verify_angles.cpp verify_ap.cpp
                verify_cluster.cpp verify_gap.py verify_lines.cpp verify_m28.py verify_m42.py
                verify_more.py verify_nine.cpp verify_offset.cpp verify_orbit.cpp verify_six.cpp
                verify_span.py""")
        yield from required(CK, """sources.sha256 dual-sources.sha256
              check_scope.py verify_proof.py package_proof.py TraceProof.lean
              replay.py replay_branches.py pinned-deps.log offset-native-v2.log
              offset-reject.log final-build.log final-goal.log final-trace.log
              final-verify.log final-scope.log Similar.lean final-similar.log""")
        yield from required(D, "counts.csv Mini.lean mini.log")
        for s in range(22):
            yield D / f"list{s:02d}.json"
        alt = EXP / "projective28"
        yield from required(alt, "README.md check.py check.log Audit28.lean")
        yield from sorted((alt / "Hepta").glob("*.lean"))
        yield from required(O, "Vertical.lean vertical.log")
        # The initial archive (before this review) has its own frozen copy of
        # this packer. The reviewed edition keeps the original Lean sources.
        yield ROOT / "核验记录.md"
        yield ROOT / "证明详解.md"
        yield from required(ROOT / "manuscript/details",
                "README.md 声明索引.md style.tex plates.py edition.py 正七边形全等五分的证明详解.pdf")
        yield from required(ROOT / "manuscript/review",
                "README.md review.tex diagrams.py textmaps.py build.py 正七边形全等五分不可行的形式化证明.pdf")
        audit = CK / "replay"
        yield from required(audit, """README.md ActualLeaf.lean actual-leaf.log AuditStatement.lean AxiomAudit.lean
              CompareStatement.lean JoinAudit.lean LeafAudit.lean Paths.lean Regions.lean
              LeafRows.lean leafrows.log leaf_numbers.py 角带六样例.md
              check_record.py check_refs.py reader-paths.log compare_products.py history.py review.py statement.py test_evidence.py tests.log
              rank28.cpp rank28.log angles42.py angles42.log rank42.cpp rank42.log 42周期表复核.md
              proof_tables.py proof-tables.log table-paths.log 详解数表复核.md GapExample.lean gap-example.log
              checker.sha256 auditors.sha256 path-manifest.json imported.sha256.gz
              axioms-apple.log join-apple.log leaf-apple.log paths-apple.log regions-apple.log
              statement-apple.log comparison-apple.log review-apple.log verifyimports.log
              core-only.log history.log search-only.log local-report.log""")
        yield from required(audit / "primary", """lean.sha256 top-audit.log top-build.log
              top-goal.log top-similar.log top-trace.log""")
        directory = audit / "linux"
        # The public snapshot includes the completed checks from the first stage.
        if (directory / "files.sha256").is_file():
            yield audit / "verified.log"
        else:
            directory = audit / "first-stage"
        index = directory / "files.sha256"
        yield index
        for line in index.read_text().splitlines():
            h, sub = line.split("  ", 1)
            validate(sub)
            p = directory / sub
            fail_if(p.suffix not in {".log", ".sha256", ".gz", ".txt"} or
                    p.resolve() != p or sha256(p.read_bytes()).hexdigest() != h, p)
            yield p
    elif kind == "search":
        yield CK / "offset-candidates-v2.zip"
        yield from required(CK, "dual-sources.sha256 六阶对偶证书.md 实位移旋转行和.md")
        yield from required(D, "choose.log trees.sha256 counts.csv CheckNine.lean nine.log")
        for tag in "67ABC":
            yield D / f"lake{tag}.log"
            if tag.isalpha():
                yield D / f"make{tag}.log"
        for s in range(22):
            yield D / f"hashes{s:02d}.txt"
            yield D / f"list{s:02d}.json"
            if s != 7:
                yield D / f"tree{s:02d}.txt.gz"
                yield D / f"g{s}.log"
        yield from required(CK / "dual07", """ax7.log demo.log dualgen.cpp hashes7.txt
                        make_volume.py tree07.txt.gz write_dual.py recheck7.log regenerate.log""")
        yield from required(O, """search.cpp simple_lp.hpp direct_lp.cpp run_kernel.py
                       dualgen.cpp make_volume.py write_dual.py strategy.cpp choose.py
                       count_dual.py run_lake.py rebuild_dual.py centroid_probe.py""")
        yield O / "README.md"
    elif kind == "tight":
        yield from required(O, """make_volume.py write_dual.py count_dual.py
                       search.cpp simple_lp.hpp direct_lp.cpp strategy.cpp""")
        yield from required(O / "thin", """README.md check.py shorten.py rebuild.py prune.inc
                  tight.inc core-apple.log s6.log generate.log short.sha256 regenerate.log
                  counts.csv rest.log core.log verify.log""")
        for s in range(22):
            yield O / "thin/trees" / f"tree{s:02d}.txt.gz"
        yield from required(CK / "replay", "pilot6.log verify_tight.py")
        packed = O / "packed"
        yield from required(packed,"README.md TestPacked.lean make.log examples.log make_compact.py check_records.py verified.log")
        yield from sorted((packed / "Hepta").glob("Packed*.lean"))
        yield from required(packed / "logs", """files.sha256 build.log goal.log audit.log
            similar.log trace.log join.log mini.log check.log rehash.log""")
    elif kind == "replay":
        yield CK / "sources.sha256"
        yield from required(CK, "TraceProof.lean replay.py replay_branches.py pinned-deps.log")
        for p in sorted((CK / "replay").rglob("*")):
            if p.is_file() and not p.name.startswith(".") and p.suffix in {
                    ".log", ".json", ".md", ".gz", ".txt", ".sha256", ".lean", ".py", ".cpp"}:
                yield p


def validate(name):
    p = PurePosixPath(name)
    fail_if(p.is_absolute() or p.as_posix() != name or not p.parts or
            any(c.startswith(".") for c in p.parts) or "\\" in name or
            any(c in name for c in "\n\r\t\0"), name)


def verify(path, expected=None):
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        fail_if(len(set(names)) != len(names), "duplicate names")
        index = {}
        for line in z.read(INDEX).decode().splitlines():
            digest, key = line.split("  ")
            validate(key)
            fail_if(key in index or key == INDEX, key)
            index[key] = digest
        fail_if(sorted(index) + [INDEX] != names, "unexpected order or extra file")
        if expected is not None:
            fail_if(set(index) != set(expected), "wrong archive content")
        total = 0
        for name, digest in index.items():
            fail_if(not stat.S_ISREG(z.getinfo(name).external_attr >> 16), name)
            data = z.read(name)
            total += len(data)
            fail_if(sha256(data).hexdigest() != digest, name)
            if expected is not None:
                fail_if(expected[name].read_bytes() != data, name)
        print("Checked archive CRCs and digests",len(index),"files",total,"uncompressed bytes")
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1048576), b""):
            h.update(chunk)
    report = h.hexdigest() + "  " + path.name + "\n"
    print(report, end="")
    if expected is not None:
        Path(str(path) + ".sha256").write_text(report)
    else:
        companion = Path(str(path) + ".sha256")
        if companion.exists():
            fail_if(companion.read_text().split("  ")[0] != h.hexdigest(), companion)


def build(path, kind):
    entries = {}
    for p in files(kind):
        name = p.relative_to(ROOT).as_posix()
        validate(name)
        fail_if(name in entries or not p.is_file() or p.resolve() != p, p)
        entries[name] = p
    fail_if(path.exists() or Path(str(path) + ".sha256").exists(), path)
    manifest = []
    with zipfile.ZipFile(path, "x") as z:
        def put(name, data):
            entry = zipfile.ZipInfo(name, date_time=(2026, 12, 28, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            method = zipfile.ZIP_STORED if name.endswith((".gz", ".zip")) else zipfile.ZIP_DEFLATED
            z.writestr(entry, data, compress_type=method, compresslevel=6)
        for name, p in sorted(entries.items()):
            data = p.read_bytes()
            manifest.append(sha256(data).hexdigest() + "  " + name + "\n")
            put(name, data)
        put(INDEX, "".join(manifest).encode())
    verify(path, entries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=["reviewed", "proof", "search", "tight", "replay", "verify"])
    parser.add_argument("path", type=Path)
    a = parser.parse_args()
    if a.kind == "verify":
        verify(a.path)
    else:
        build(a.path, a.kind)
