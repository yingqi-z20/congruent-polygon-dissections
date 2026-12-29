module
public import Hepta.BowInput

@[expose] public section
namespace Hepta.Bow


structure Job where
  m : ℕ
  center : ℤ
  special : Bool
  deriving DecidableEq

def Job.edge (g : Job) (f : Bool) : ℤ := if f then g.center+2*g.m else g.center-2*g.m
def Job.rot (g : Job) : Form := ⟨g.center,0,2,-2⟩
def lhs : Form := ⟨0,2,2,0⟩
def rhs : Form := ⟨0,-2,2,0⟩

def axis (j : ℕ) := if j=0 then lhs else if j=1 then rhs else Form.const 0
def normal (j : ℕ) : ℤ := 4*j+2

def arc (i : ℕ) : Form :=
  if i=0 then lhs+lhs else if i=1 then rhs+rhs else if i=2 then lhs else
    if i=3 then rhs else lhs+rhs

def rev (i : ℕ) := decide (i=0 ∨ i=1 ∨ i=4)
def phase (j : ℕ) := Form.const (normal j)

def Job.base (g : Job) (e : Bool) (k j : ℕ) : Shot :=
  ⟨.inner,normal j,g.edge e,phase j+axis k-g.rot⟩

def Job.intoX (g : Job) (e : Bool) (i j : ℕ) : Shot :=
  if rev i then ⟨.mirror,normal j,-g.edge e,phase j+g.rot+g.rot-arc i⟩
  else ⟨.outer,normal j,g.edge e,phase j+arc i⟩

def Job.intoY (g : Job) (e : Bool) (i k j : ℕ) : Shot :=
  ⟨.inner,normal j,g.edge e,phase j+arc i-g.rot+(if rev i then -axis k else axis k)⟩

def Job.tangent (g : Job) (e : Bool) (i : ℕ) (b : Bool) : Shot :=
  let s := if b then (2:ℤ) else -2
  let p : Form := if i=2 then ⟨7,1,1,0⟩ else ⟨-7,-1,1,0⟩
  ⟨.tangent,0,g.edge e,Form.const (s-g.edge e)+p⟩

def Job.pin (g : Job) (l : ℕ) (b minus : Bool) (j : ℕ) : Shot :=
  ⟨.pin,normal j,if b then -4*l else 4*l,
    phase j+g.rot-(if b then rhs else lhs)+Form.const (if minus then 14 else 0)⟩

inductive Aim where
  | bound (j : ℕ)
  | base (e : Bool) (k j : ℕ)
  | intoX (e : Bool) (i j : ℕ)
  | intoY (e : Bool) (i k j : ℕ)
  | tangent (e : Bool) (i : ℕ) (b : Bool)
  | pin (l : ℕ) (b minus : Bool) (j : ℕ)
  deriving DecidableEq

/-- Bits are indexed by 4*high + low. Each bit denotes one pair of choices. -/
def markMask (e : Bool) (i : ℕ) : ℕ :=
  if e then
    if i=0 then 0x00ff else if i=1 then 0x0f0f else if i=2 then 0x0f00 else
    if i=3 then 0x00f0 else if i=4 then 0xf000 else 0
  else
    if i=0 then 0x3333 else if i=1 then 0x5555 else if i=2 then 0x4444 else
    if i=3 then 0x2222 else if i=4 then 0x8888 else 0

def Aim.mask (g : Job) : Aim → ℕ
  | .intoX e i _ | .intoY e i _ _ => markMask e i
  | .tangent e i _ => if !g.special && (i==2 || i==3) then markMask e i else 0
  | .pin l _ minus _ => if g.m<l && l≤3 && (!minus || g.special) then 0xffff else 0
  | _ => 0xffff

def Box.minR (w : Box) := max 0 (max w.lo.r (-w.hi.r))
def Box.minQ (w : Box) := max 0 (max w.lo.q (-w.hi.q))
def Box.small (w : Box) := (w.hi.d-w.minR+1)/2

def bound (g : Job) (w : Box) (i : ℕ) : Plane :=
  match i with
  | 0 => ⟨1,0,0,3⟩
  | 1 => ⟨-1,0,0,3⟩
  | 2 => ⟨0,1,0,3⟩
  | 3 => ⟨0,-1,0,3⟩
  | 4 => ⟨0,0,1,1⟩
  | 5 => ⟨0,0,-100,if g.special then -20 else -13⟩
  | _ => if !g.special && w.small<fixed 4 then
      ⟨0,0,-Dial.sin (fixed 4-w.small),4-Dial.sin (fixed 2-w.small)⟩ else Plane.zero

def Aim.plane (g : Job) (w : Box) : Aim → Plane
  | .bound i => Bow.bound g w i
  | .base e k j => (g.base e k j).plane w
  | .intoX e i j => (g.intoX e i j).plane w
  | .intoY e i k j => (g.intoY e i k j).plane w
  | .tangent e i b => (g.tangent e i b).plane w
  | .pin l b minus j => (g.pin l b minus j).plane w

end Hepta.Bow

