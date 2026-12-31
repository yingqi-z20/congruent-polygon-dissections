"""Generate the kernel certificate data for the (9,24) existence proof.

Mirrors Existence/Nine/Table.lean exactly.  Run from the repository root:
    python3 -B existence/tools/nine_gen.py emit
"""
import sys, pathlib
sys.set_int_max_str_digits(0)
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from nine_base import v, load, ROOT

OUT = ROOT / "existence/Existence/Nine/Data"

# ---------------------------------------------------------------- Z6 values
def add(x, y): return tuple(a + b for a, b in zip(x, y))
def sub(x, y): return tuple(a - b for a, b in zip(x, y))
def neg(x): return tuple(-a for a in x)
def rot1(x):
    c0, c1, c2, c3, c4, c5 = x
    return (-c5, c0, c1, c2 - c5, c3, c4)
def rot(k, x):
    for _ in range(k): x = rot1(x)
    return x
def bar(x):
    a, b, c, d, e, f = x
    return (a - d, -c, -b, -d, f - c, e - b)
def mul(x, y):
    acc = (0,) * 6
    for i, ci in enumerate(x):
        acc = add(acc, tuple(ci * a for a in rot(i, y)))
    return acc

VZ = (-6, 12, 12, -12, 24, -12)
CZ = (0, 0, 0, 0, -9, -9)
assert VZ == v.V and CZ == v.C
def labelV(l): return rot(l, VZ) if l < 9 else neg(rot(l - 9, VZ))
assert all(labelV(l) == v.DIRECTIONS[l] for l in range(18))

def bias(s):
    assert -1024 <= s < 1024, s
    return s + 1024
def keyCode(e, x):
    c = 0
    for s in x: c = c * 2048 + bias(s)
    return c * 2 + (1 if e else 0)
def unrot(j, x): return rot((9 - j) % 9, x)

def file_(e, n, amt):
    nb = bar(n)
    if n == nb: return (e, n), keyCode(e, n), 0
    c1, c2 = keyCode(e, n), keyCode(e, nb)
    if c1 <= c2: return (e, n), c1, amt
    return (e, nb), c2, -amt

def endIdx(m, k, t):
    if t == 0: return m - 1 if k == 0 else k - 1
    return k

# ---------------------------------------------------------------- sign tests (exact)
def sign_re(x): return v.sign(x)

# ---------------------------------------------------------------- polygons
def poly_words(polys):
    """vertices and classes as stored: vertex i, class of edge (i-1 -> i)."""
    out = []
    for p in polys:
        verts = [q for q, _ in p]
        cls = [(1 if e == 1 else 0, j % 9) for q, (j, e, b) in p]
        out.append((verts, cls))
    return out

C18 = v.C
Y0 = ([C18, (36, 0, 0, 0, 0, 0), (18, 18, 0, 0, 0, 0), (0, 0, 0, 0, 0, -18)],
      [(1, 0), (0, 0), (1, 5), (0, 5)])
WT = ([(0,) * 6, (18, 0, 0, 0, 0, 0), (9, 9, 0, 0, 0, 0)], [(0, 5), (0, 0), (1, 5)])

def check_classes(verts, cls):
    m = len(verts)
    for i in range(m):
        d = sub(verts[i], verts[i - 1])
        e, j = cls[i]
        dn = unrot(j, d)
        assert bar(dn) == (neg(dn) if e else dn), (verts, cls, i)

def vword(verts, cls):
    m = len(verts)
    assert 3 <= m <= 8
    w = m
    for i, q in enumerate(verts):
        for t, s in enumerate(q):
            assert -512 <= s < 512
            w |= (s + 512) << (4 + 60 * i + 10 * t)
    for i, (e, j) in enumerate(cls):
        w |= (16 * e + j) << (484 + 5 * i)
    return w

# ---------------------------------------------------------------- data
def build():
    polys, rows = load()
    NC = len(polys)
    pw = poly_words(polys)
    for verts, cls in pw: check_classes(verts, cls)
    check_classes(*Y0); check_classes(*WT)
    return NC, pw, rows

def tgt_records(NC, pw, rows, B=24576):
    recs = []
    for c, ((verts, cls), row) in enumerate(zip(pw, rows)):
        m = len(verts)
        for l in range(18):
            a = row[l]
            if a <= 0: continue
            for k in range(m):
                e, j = cls[k]
                for t in range(2):
                    p = add(verts[endIdx(m, k, t)], labelV(l))
                    amt = a if t == 0 else -a
                    key, code, am = file_(e, unrot(j, p), amt)
                    r = ((c * 8 + k) * 32 + l) * 2 + t
                    recs.append((code, r, key, am))
    verts, cls = Y0
    for k in range(4):
        e, j = cls[k]
        for t in range(2):
            p = verts[endIdx(4, k, t)]
            amt = -B if t == 0 else B
            key, code, am = file_(e, unrot(j, p), amt)
            r = ((NC * 8 + k) * 32 + 0) * 2 + t
            recs.append((code, r, key, am))
    recs.sort()
    return recs

def src_records(NC, pw):
    recs = []
    for c, vc in enumerate(pw + [None, WT]):
        if vc is None: continue
        verts, cls = vc
        m = len(verts)
        for k in range(m):
            e, j = cls[k]
            for t in range(2):
                p = verts[endIdx(m, k, t)]
                amt = 1 if t == 0 else -1
                if c == NC + 1: amt = -amt
                key, code, am = file_(e, unrot(j, p), amt)
                r = ((c * 8 + k) * 32 + 0) * 2 + t
                recs.append((code, r, key, am))
    recs.sort()
    return recs

def simulate(recs):
    """Run the Lean checker logic; return per-position states."""
    s = 0; lastkey = None; lastcomp = 0
    for code, r, key, am in recs:
        comp = code * 2**24 + r
        assert comp > lastcomp
        assert key == lastkey or s == 0, (key, lastkey, s)
        s += am; lastkey = key; lastcomp = comp
    assert s == 0
    return True

if __name__ == "__main__":
    NC, pw, rows = build()
    print("chambers", NC)
    tr = tgt_records(NC, pw, rows); print("target records", len(tr)); simulate(tr)
    sr = src_records(NC, pw); print("source records", len(sr)); simulate(sr)
    print("ok")

# ---------------------------------------------------------------- Lean emission
HEADER = """module

public import Existence.Nine.Table

@[expose] public section

namespace Existence.Nine.Data
"""
FOOTER = "\nend Existence.Nine.Data\n"

def tree(name, items, lo, hi, base=0):
    """bif-tree over indices [lo,hi) of a dict items; leaves are literals (0 if missing)."""
    if hi - lo == 1:
        return str(items.get(lo, 0))
    mid = (lo + hi) // 2
    return f"(bif Nat.blt c {mid} then {tree(name, items, lo, mid)} else {tree(name, items, mid, hi)})"

def emit_table(name, words, block=1024):
    """words: dict index -> Nat. Emits Data/<Name><k>.lean blocks and Data/<Name>.lean top."""
    n = max(words) + 1
    nblocks = (n + block - 1) // block
    mods = []
    for b in range(nblocks):
        lo, hi = b * block, min(n, (b + 1) * block)
        mod = f"{name}{b}"
        body = tree(name, words, lo, hi)
        txt = HEADER + f"\n/-- block {b} of `{name}`: indices [{lo},{hi}). -/\n" \
              f"def {name}_{b} (c : Nat) : Nat :=\n  {body}\n" + FOOTER
        (OUT / f"{mod}.lean").write_text(txt)
        mods.append((mod, lo, hi))
    def top(bl, bh):
        if bh - bl == 1:
            return f"{name}_{bl} c"
        mid = (bl + bh) // 2
        return f"(bif Nat.blt c {mods[mid][1]} then {top(bl, mid)} else {top(mid, bh)})"
    imports = "".join(f"public import Existence.Nine.Data.{m}\n" for m, _, _ in mods)
    txt = ("module\n\n" + imports + "\n@[expose] public section\n\nnamespace Existence.Nine.Data\n\n"
           f"def {name} (c : Nat) : Nat :=\n  bif Nat.blt c {n} then {top(0, len(mods))} else 0\n" + FOOTER)
    (OUT / f"{name}.lean").write_text(txt)

def sz(vv): return f"⟨{max(vv,0)}, {max(-vv,0)}⟩"
def z6(x): return "⟨" + ", ".join(sz(a) for a in x) + "⟩"
def key_lit(key):
    if key is None: return "(false, Z6.zero)"
    e, x = key
    return f"({'true' if e else 'false'}, {z6(x)})"

def states(recs, size):
    """chunk boundaries with states (comp, key, sum)"""
    out = []; s = 0; lastkey = None; lastcomp = 0
    st = [(0, None, 0)]
    chunks = []
    for i in range(0, len(recs), size):
        ch = recs[i:i + size]
        for code, r, key, am in ch:
            lastcomp = code * 2**24 + r; lastkey = key; s += am
        chunks.append([r for _, r, _, _ in ch])
        st.append((lastcomp, lastkey, s))
    return chunks, st

def pack(ids, w=23):
    x = 0
    for i, r in enumerate(ids):
        assert r < 2**w
        x |= r << (w * i)
    return x

def emit_chunks(prefix, recs, size, recfun, first=None, sub="Chunks"):
    chunks, st = states(recs, size)
    (OUT / sub).mkdir(exist_ok=True)
    rng = range(len(chunks)) if first is None else range(first)
    for j in rng:
        ids = chunks[j]
        (c0, k0, s0), (c1, k1, s1) = st[j], st[j + 1]
        txt = ("module\n\npublic import Existence.Winding.Records\npublic import Existence.Nine.Data.TabV\n"
               "public import Existence.Nine.Data.TabW\n\n@[expose] public section\n\n"
               "namespace Existence.Nine.Data\nopen Existence Existence.Nine Existence.Nine.Table\n\n"
               f"def {prefix}Ids{j} : Nat := {pack(ids)}\n\n"
               "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               f"theorem {prefix}Ok{j} : Records.check keyEq ({recfun}) (Records.unpack 23 8388607 {len(ids)} {prefix}Ids{j})\n"
               f"    {c0} {key_lit(k0)} {sz(s0)} {c1} {key_lit(k1)} {sz(s1)} = true := by\n  decide +kernel\n"
               + FOOTER)
        (OUT / sub / f"{prefix}{j}.lean").write_text(txt)
    return chunks, st

def tables(NC, pw, rows):
    tv = {c: vword(*vc) for c, vc in enumerate(pw)}
    tv[NC] = vword(*Y0); tv[NC + 1] = vword(*WT)
    tw = {}
    for c, row in enumerate(rows):
        w = 0
        for l, a in enumerate(row):
            assert 0 <= a < 32768
            w |= a << (15 * l)
        tw[c] = w
    return tv, tw

def main_emit(size=4096, nbench=None):
    OUT.mkdir(parents=True, exist_ok=True)
    NC, pw, rows = build()
    tv, tw = tables(NC, pw, rows)
    emit_table("TabV", tv)
    emit_table("TabW", tw)
    tr = tgt_records(NC, pw, rows)
    emit_chunks("tgt", tr, size, f"tgtRec {NC} 24576 TabV TabW", first=nbench)
    return NC

# ---------------------------------------------------------------- zero-entry certificates
def re_sign(x): return v.sign(x)

def zero_code(verts, l):
    tr = labelV(l)
    pts = [add(p, tr) for p in verts]
    for j in range(9):
        if all(re_sign(add(rot(j, q), tuple(2 * a for a in CZ))) <= 0 for q in pts):
            return 1 + j
    assert all(re_sign(sub(rot(k, q), CZ)) <= 0 for q in pts for k in range(9)), "no certificate"
    return 10

def tables_full(NC, pw, rows):
    tv = {c: vword(*vc) for c, vc in enumerate(pw)}
    tv[NC] = vword(*Y0); tv[NC + 1] = vword(*WT)
    tw = {}
    nA = nB = 0
    for c, ((verts, cls), row) in enumerate(zip(pw, rows)):
        w = 0
        for l, a in enumerate(row):
            assert 0 <= a < 32768
            w |= a << (15 * l)
            if a == 0:
                z = zero_code(verts, l)
                if z == 10: nB += 1
                else: nA += 1
                w |= z << (270 + 4 * l)
        tw[c] = w
    print("zero certificates: case A", nA, "case B", nB)
    return tv, tw

def emit_cells(NC, block):
    (OUT / "Cells").mkdir(exist_ok=True)
    k = 0
    names = []
    for lo in range(0, NC, block):
        n = min(block, NC - lo)
        txt = ("module\n\npublic import Existence.Nine.Data.TabV\npublic import Existence.Nine.Data.TabW\n\n"
               "@[expose] public section\n\nnamespace Existence.Nine.Data\nopen Existence.Nine.Table\n\n"
               "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               f"theorem cellsOk{k} : cellsOK 24576 TabV TabW {lo} {n} = true := by\n  decide +kernel\n" + FOOTER)
        (OUT / "Cells" / f"cell{k}.lean").write_text(txt)
        names.append((k, lo, n)); k += 1
    return names

# ---------------------------------------------------------------- full emission
def state_lit(st):
    c, k, s = st
    return f"({c}, {key_lit(k)}, {sz(s)})"

def emit_all_chunks(prefix, recs, size, recfun, chain_name):
    chunks, st = states(recs, size)
    (OUT / "Chunks").mkdir(exist_ok=True)
    for j, ids in enumerate(chunks):
        (c0, k0, s0), (c1, k1, s1) = st[j], st[j + 1]
        txt = ("module\n\npublic import Existence.Winding.Records\npublic import Existence.Nine.Data.TabV\n"
               "public import Existence.Nine.Data.TabW\n\n@[expose] public section\n\n"
               "namespace Existence.Nine.Data\nopen Existence Existence.Nine Existence.Nine.Table\n\n"
               f"def {prefix}Ids{j} : Nat := {pack(ids)}\n\n"
               "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               f"theorem {prefix}Ok{j} : Records.check keyEq ({recfun}) (Records.unpack 23 8388607 {len(ids)} {prefix}Ids{j})\n"
               f"    {c0} {key_lit(k0)} {sz(s0)} {c1} {key_lit(k1)} {sz(s1)} = true := by\n  decide +kernel\n"
               + FOOTER)
        (OUT / "Chunks" / f"{prefix}{j}.lean").write_text(txt)
    # stitch
    imports = "".join(f"public import Existence.Nine.Data.Chunks.{prefix}{j}\n" for j in range(len(chunks)))
    segs = ",\n    ".join(f"(Records.unpack 23 8388607 {len(ids)} {prefix}Ids{j}, {state_lit(st[j+1])})"
                           for j, ids in enumerate(chunks))
    proof = "trivial"
    for j in reversed(range(len(chunks))):
        proof = f"And.intro {prefix}Ok{j} ({proof})" if j < len(chunks) - 1 or True else proof
    txt = ("module\n\n" + imports + "\n@[expose] public section\n\nnamespace Existence.Nine.Data\n"
           "open Existence Existence.Nine Existence.Nine.Table\n\n"
           f"/-- The {len(chunks)} checked chunks, each with its output state. -/\n"
           f"def {prefix}Segs : List (List Nat × (Nat × (Bool × Z6) × SZ)) := [\n    {segs}]\n\n"
           f"theorem {chain_name} : Records.Chain keyEq ({recfun}) (0, (false, Z6.zero), ⟨0, 0⟩) {prefix}Segs :=\n"
           f"  {proof}\n\n"
           f"set_option maxRecDepth 6000 in\nset_option maxHeartbeats 0 in\n/-- Total number of entries. -/\ntheorem {prefix}Count : ({prefix}Segs.map Prod.fst).flatten.length = {len(recs)} := by\n"
           f"  simp only [{prefix}Segs, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,\n"
           f"    List.length_append, Records.unpack_length, List.length_nil]\n"
           + FOOTER)
    (OUT / f"{chain_name[0].upper() + chain_name[1:]}.lean").write_text(txt)
    final = st[-1]
    assert final[2] == 0
    return len(chunks), final

def emit_cells_all(NC, block):
    (OUT / "Cells").mkdir(exist_ok=True)
    names = []
    for k, lo in enumerate(range(0, NC, block)):
        n = min(block, NC - lo)
        txt = ("module\n\npublic import Existence.Nine.Data.TabV\npublic import Existence.Nine.Data.TabW\n\n"
               "@[expose] public section\n\nnamespace Existence.Nine.Data\nopen Existence.Nine.Table\n\n"
               "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               f"theorem cellsOk{k} : cellsOK 24576 TabV TabW {lo} {n} = true := by\n  decide +kernel\n" + FOOTER)
        (OUT / "Cells" / f"cell{k}.lean").write_text(txt)
        names.append((k, lo, n))
    imports = "".join(f"public import Existence.Nine.Data.Cells.cell{k}\n" for k, _, _ in names)
    body = "\n".join(f"  · exact cellsOk{k}" for k, _, _ in names)
    txt = ("module\n\n" + imports + "\n@[expose] public section\n\nnamespace Existence.Nine.Data\n"
           "open Existence.Nine.Table\n\n"
           f"/-- Blocks of the chamber validation: `(lo, n)` pairs. -/\n"
           f"def cellBlocks : List (Nat × Nat) := [{', '.join(f'({lo}, {n})' for _, lo, n in names)}]\n\n"
           "theorem cellBlocksOk : ∀ b ∈ cellBlocks, cellsOK 24576 TabV TabW b.1 b.2 = true := by\n"
           "  intro b hb\n  simp only [cellBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb\n"
           "  rcases hb with " + " | ".join("rfl" for _ in names) + "\n" + body + "\n" + FOOTER)
    (OUT / "CellsAll.lean").write_text(txt)
    return names

def emit_everything(size=4096, block=256):
    OUT.mkdir(parents=True, exist_ok=True)
    NC, pw, rows = build()
    tv, tw = tables_full(NC, pw, rows)
    emit_table("TabV", tv); emit_table("TabW", tw)
    tr = tgt_records(NC, pw, rows)
    nt, ft = emit_all_chunks("tgt", tr, size, f"tgtRec {NC} 24576 TabV TabW", "tgtChain")
    sr = src_records(NC, pw)
    ns, fs = emit_all_chunks("src", sr, size, f"srcRec {NC} {NC + 1} TabV", "srcChain")
    emit_cells_all(NC, block)
    print("target chunks", nt, "final", ft[0]); print("source chunks", ns, "final", fs[0])
    return NC, ft, fs

if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "emit":
    emit_everything()
