module
public import Hepta.DialInput

@[expose] public section
namespace Hepta.Bow


/-- Half-turn units. The three coordinates are d, r and q. -/
structure Triple where
  d : ℤ
  r : ℤ
  q : ℤ
  deriving DecidableEq

structure Box where
  lo : Triple
  hi : Triple
  deriving DecidableEq

/-- k / 14 + (a*d + b*r + c*q) / 2 -/
structure Form where
  k : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def Form.const (k : ℤ) : Form := ⟨k,0,0,0⟩
instance : Add Form := ⟨fun p q => ⟨p.k+q.k,p.a+q.a,p.b+q.b,p.c+q.c⟩⟩
instance : Neg Form := ⟨fun p => ⟨-p.k,-p.a,-p.b,-p.c⟩⟩
instance : Sub Form := ⟨fun p q => p+ -q⟩

def fixed (k : ℤ) : ℤ := k*(Dial.scale/14)

def Form.center (p : Form) (w : Box) : ℤ :=
  (4*fixed p.k + p.a*(w.lo.d+w.hi.d) + p.b*(w.lo.r+w.hi.r) + p.c*(w.lo.q+w.hi.q))/4

def Form.radius (p : Form) (w : Box) : ℤ :=
  (|p.a| *(w.hi.d-w.lo.d) + |p.b| *(w.hi.r-w.lo.r) + |p.c| *(w.hi.q-w.lo.q))/4 + 2

/-- Three linear unknowns x, y, z satisfy a*x + b*y + c*z ≤ d. -/
structure Plane where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def Plane.zero : Plane := ⟨0,0,0,0⟩
def Plane.add (p q : Plane) : Plane := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def Plane.times (n : ℕ) (p : Plane) : Plane := ⟨n*p.a,n*p.b,n*p.c,n*p.d⟩
def Plane.reject (p : Plane) : Bool :=
  decide (p.d+3*|p.a|+3*|p.b|+max 0 (-p.c)<0)

inductive Kind where
  | inner
  | outer
  | mirror
  | tangent
  | pin
  deriving DecidableEq

structure Shot where
  k : Kind
  normal : ℤ
  v : ℤ
  angle : Form
  deriving DecidableEq

def Kind.base (k : Kind) (n : ℤ) : Plane :=
  match k with
  | .inner => ⟨0,0,-Dial.cos (fixed n),0⟩
  | .tangent => Plane.zero
  | _ => ⟨Dial.cos (fixed n),-Dial.sin (fixed n),0,0⟩

def Kind.shift (k : Kind) (i : ℤ) : Plane :=
  match k with
  | .pin => ⟨0,0,Dial.cos i,0⟩
  | .mirror => ⟨-Dial.cos i,-Dial.sin i,0,0⟩
  | _ => ⟨-Dial.cos i,Dial.sin i,0,0⟩

def Kind.cap (k : Kind) : ℤ := if k=.tangent then 0 else 9009690

def slack (r : ℤ) := 28+63000000*r/Dial.scale

def Shot.plane (s : Shot) (w : Box) : Plane :=
  let i := s.angle.center w
  let a := (s.k.base s.normal).add (s.k.shift i)
  ⟨a.a,a.b,a.c,s.k.cap + slack (s.angle.radius w) - Dial.cos (i+fixed s.v)⟩

end Hepta.Bow

