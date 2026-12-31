module

public import Poly.WindingCheck
public import Poly.WindingRingBasic

@[expose] public section

/-! The prototype is a union of positively oriented triangles. Each motion
is an integer power of the basic rotation after optional conjugation,
followed by a translation. Frame triangles are counted negatively. -/
namespace Poly.Winding

structure Face where
  a : V
  b : V
  c : V

def Face.side (u : Face) (j : ℕ) : V × V :=
  if j = 0 then (u.a,u.b) else if j = 1 then (u.b,u.c) else (u.c,u.a)

def Face.rev (u : Face) : Face := ⟨u.a,u.c,u.b⟩

structure Motion where
  j : ℕ
  reflect : Bool
  t : V

def Motion.act (g : Motion) (n : ℕ) (p : V) : V :=
  turn n g.j (if g.reflect then flip n p else p) + g.t

def Motion.applyFace (g : Motion) (n : ℕ) (u : Face) : Face :=
  let v : Face := ⟨g.act n u.a, g.act n u.b, g.act n u.c⟩
  if g.reflect then v.rev else v

structure Diagram where
  n : ℕ
  k : ℕ
  t : ℕ
  seed : V
  base : ℕ → Face
  pose : ℕ → Motion
  mate : ℕ → ℕ
  back : ℕ → ℕ

namespace Diagram
variable (D : Diagram)

def placed (g i : ℕ) := (D.pose g).applyFace D.n (D.base i)

def outer (j : ℕ) : Face :=
  ⟨0, turn D.n j D.seed, turn D.n (j+1) D.seed⟩

def count := D.k * D.t + D.n

def face (i : ℕ) : Face :=
  if i < D.k * D.t then D.placed (i / D.t) (i % D.t)
  else D.outer (i - D.k * D.t)

def oriented (i : ℕ) : Face :=
  if i < D.k * D.t then D.face i else (D.face i).rev

def side (i : ℕ) : V × V := (D.oriented (i/3)).side (i%3)

def triangleOk (i : ℕ) : Bool :=
  let u := D.face i
  positive D.n u.a u.b u.c

def baseOk (i : ℕ) : Bool :=
  let u := D.base i
  positive D.n u.a u.b u.c

def matchOk (i : ℕ) : Bool :=
  let j := D.mate i
  let e := D.side i
  let v := D.side j
  decide (j < D.count*3) && (D.back j == i) &&
    (e.1 == v.2) && parallel D.n e.1 e.2 v.1 v.2

structure Verified : Prop where
  arms : D.n = 10 ∨ D.n = 12
  present : 0 < D.t
  baseValid : Checked D.baseOk 0 D.t
  positive : Checked D.triangleOk 0 D.count
  paired : Checked D.matchOk 0 (D.count*3)

end Diagram

/-- Read a triangle encoded by twelve consecutive ten-bit fields. Decoding
is total. A malformed entry must pass exactly the same geometric tests. -/
def unpackPoint (w : ℕ) : V :=
  (((w % 1024 : ℕ) : ℤ) - 512,
   (((w >>> 10) % 1024 : ℕ) : ℤ) - 512,
   (((w >>> 20) % 1024 : ℕ) : ℤ) - 512,
   (((w >>> 30) % 1024 : ℕ) : ℤ) - 512)

def unpackFace (w : ℕ) : Face :=
  ⟨unpackPoint w, unpackPoint (w >>> 40), unpackPoint (w >>> 80)⟩

def readIndex (words : ℕ → ℕ) (i : ℕ) : ℕ :=
  (words (i / 256) >>> ((i % 256)*16)) % 65536

def readFace (words : ℕ → ℕ) (i : ℕ) : Face :=
  unpackFace (words (i / 32) >>> ((i % 32)*120))

end Poly.Winding
