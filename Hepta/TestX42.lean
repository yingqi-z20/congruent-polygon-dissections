module

/-! Order 42, the orbit (0,1,13) | (0,3). Arithmetic for a rank-three
minor of the four-variable return equation, all computed in naturals. -/

@[expose] public section
namespace Hepta.X42

structure V4 (R : Type) where
  x : R
  y : R
  z : R
  t : R

structure V3 (R : Type) where
  a : R
  b : R
  c : R

structure Six (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

structure Line (R : Type) where
  A : R
  B : R
  C : R
  U : R
  D : R
  E : R

structure Row (R : Type) where
  p : Line R
  q : Line R

def rootN (n : Nat) := 105^(n%7)%1009

def lineN (w : Six Nat) (h j m n : Nat) : Line Nat :=
  let r := m * 3^j
  let s := n * 5^j
  ⟨rootN h + rootN (r*w.a+s*w.b+6*h),
   rootN (r*w.c+s*w.d), rootN (r*w.e+s*w.f+3*h),
   rootN (6*h) + rootN (r*w.b+s*w.a+h),
   rootN (r*w.d+s*w.c), rootN (r*w.f+s*w.e+4*h)⟩

def rowN (w : Six Nat) (h j m n : Nat) : Row Nat :=
  ⟨lineN w h j m n,lineN w h (j+3) m n⟩

def scaleN (r : Row Nat) := r.p.A*r.q.A

def stepN (r : Row Nat) (v : V4 Nat) : V4 Nat :=
  let y := r.p.U*v.z+r.p.D*v.x+r.p.E*v.y
  let t := r.q.U*v.t+r.q.D*v.y+r.q.E*v.x
  ⟨(r.p.B*y+r.p.C*t+1008*v.x)*r.q.A,
   (r.q.B*t+r.q.C*y+1008*v.y)*r.p.A,
   1008*scaleN r*y,1008*scaleN r*t⟩

def diffN (w v : V4 Nat) (s : Nat) : V3 Nat :=
  let t := w.t+1008*s*v.z
  ⟨w.x+1008*s*v.y+t, w.y+1008*s*v.x+2*t, w.z+1008*s*v.t+3*t⟩

def colN (a b c : Row Nat) (v : V4 Nat) :=
  diffN (stepN c (stepN b (stepN a v))) v (scaleN a*scaleN b*scaleN c)

def detN (u v w : V3 Nat) :=
  u.a*(v.b*w.c+1008*v.c*w.b) + u.b*(v.c*w.a+1008*v.a*w.c) +
  u.c*(v.a*w.b+1008*v.b*w.a)

def raw (s : Six Nat) (p q h : Nat) :=
  let a := rowN s h 0 p q
  let b := rowN s h 1 p q
  let c := rowN s h 2 p q
  detN (colN a b c ⟨1,0,0,4⟩) (colN a b c ⟨0,1,0,5⟩) (colN a b c ⟨0,0,1,6⟩)

def all (p : Nat → Bool) := p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6
def success (s : Six Nat) (p q : Nat) := all (fun h => !(raw s p q h%1009 == 0))

def projective (a b c d e f : Nat) : Bool :=
  a == 1 || (a == 0 && (b == 1 || (b == 0 && (c == 1 || (c == 0 &&
    (d == 1 || (d == 0 && (e == 1 || (e == 0 && f == 1)))))))))

def valid (a b c d e f : Nat) : Bool :=
  let w : Six Nat := ⟨a,b,c,d,e,f⟩
  !(projective a b c d e f) || success w 1 3 || success w 1 0 || success w 2 6 || success w 1 1

def batch (a b c d) := all fun e => all (valid a b c d e)

end Hepta.X42
