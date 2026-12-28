"""Build the projective proof in a fresh isolated directory.
Run from formal after lake build Hepta.Labels:
  LEAN_NUM_THREADS=1 lake env python3 ../experiments/projective28/check.py /new/path

The four replacement sources live beside this script. The other 7 modules in
the order 28 calculation are rebuilt from formal. Use the ordinary upstream
imports exactly through Hepta.Labels, with no previous order 28 proof in the
search path. No file in the main library is changed.
"""
from pathlib import Path
import os
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent.parent / "formal"
sys.path.insert(0, str(FORMAL.parent / "checkpoint"))
from replay import collect

ORDER = ["Check28", "Checked28", "Interpret28", "Transfer28", "Walk28",
         "Waves28", "Standard28", "Quartic", "SixCoordinates", "Shift28", "Exclude28"]


def main(dst):
    if Path.cwd().resolve() != FORMAL:
        raise SystemExit("Run from formal/ with lake env python3")
    root = dst.resolve()
    root.mkdir(parents=True, exist_ok=False)
    (root / "Hepta").mkdir()
    base = (FORMAL / ".lake/build/lib/lean").resolve()
    paths = [Path(v).resolve() for v in os.environ["LEAN_PATH"].split(os.pathsep) if v]
    if base not in paths:
        raise SystemExit("Use lake env python3 as shown in the docstring")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(root if v == base else v) for v in paths),
               LEAN_NUM_THREADS="1")
    upstream = []
    collect("Hepta.Labels", upstream, set())
    print("Upstream modules through Hepta.Labels", len(upstream), flush=True)
    for mod in upstream:
        name = Path(mod.replace(".", "/"))
        if name.stem in ORDER:
            raise SystemExit("Unexpected dependency " + mod)
        for ext in [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]:
            obj = name.with_suffix(ext)
            if (base / obj).exists():
                (root / obj).symlink_to(base / obj)
            elif ext == ".olean":
                raise SystemExit("Missing " + str(obj) + ". Run lake build Hepta.Labels first.")
    def run(*args):
        print("+", *args, flush=True)
        t = time.monotonic()
        subprocess.run(args, cwd=root, env=env, check=True)
        print("elapsed", round(time.monotonic() - t, 2), "exit 0", flush=True)

    run("lean", "--version")
    for mod in ORDER:
        src = Path("Hepta", mod + ".lean")
        source = HERE / src if (HERE / src).is_file() else FORMAL / src
        print("source", source.relative_to(FORMAL.parent), flush=True)
        (root / src).write_bytes(source.read_bytes())
        run("lean", "-o", str(src.with_suffix(".olean")), str(src))
    (root / "Audit28.lean").write_bytes((HERE / "Audit28.lean").read_bytes())
    run("lean", "Audit28.lean")
    run("leanchecker", "-v", *("Hepta." + n for n in ORDER))
    print("Verified projective alternative", len(ORDER), "modules", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    main(Path(sys.argv[1]))
