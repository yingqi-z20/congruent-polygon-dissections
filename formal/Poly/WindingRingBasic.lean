module

public import Poly.WindingBasic

@[expose] public section

/-! Exact integral coordinates in the basis 1, f, r, fr, where r is the
primitive nth root used for the polygon and f is twice its real part.
All functions needed by the certificate checker reduce in the kernel. -/
namespace Poly.Winding
open Hepta

abbrev V := ℤ × ℤ × ℤ × ℤ

noncomputable def f (n : ℕ) : ℝ := 2 * (root n).re

noncomputable def val (n : ℕ) (p : V) : ℂ :=
  (p.1 : ℂ) + p.2.1 * (f n : ℂ) + (p.2.2.1 + p.2.2.2 * (f n : ℂ)) * root n

namespace Quadratic

abbrev Q := ℤ × ℤ

def first (p : V) : Q := (p.1,p.2.1)
def second (p : V) : Q := p.2.2

def prod (n : ℕ) (u v : Q) : Q :=
  let a := u.1*v.1
  let b := u.1*v.2 + u.2*v.1
  let c := u.2*v.2
  if n = 10 then (a+c,b+c) else (a+3*c,b)

def cross (n : ℕ) (u v : V) : Q :=
  prod n (first u) (second v) - prod n (second u) (first v)

def step (n : ℕ) (p : V) : V :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2.1
  let d := p.2.2.2
  if n = 10 then (-c,-d,a+d,b+c+d) else (-c,-d,a+3*d,b+c)

/-- Strict positivity of x + y√D using only integers. -/
def signTest (D x y : ℤ) : Bool :=
  if 0 ≤ x then decide (0 < y) || decide (D*y*y < x*x)
  else decide (0 < y) && decide (x*x < D*y*y)

def isPos (n : ℕ) (w : Q) : Bool :=
  if n = 10 then signTest 5 (2*w.1+w.2) w.2 else signTest 3 w.1 w.2

end Quadratic

def turn (n : ℕ) : ℕ → V → V
  | 0, p => p
  | j+1, p => Quadratic.step n (turn n j p)

def flip (n : ℕ) (p : V) : V :=
  let q := Quadratic.step n p
  (q.2.2.1,q.2.2.2,q.1,q.2.1)

def positive (n : ℕ) (p q r : V) : Bool :=
  Quadratic.isPos n (Quadratic.cross n (q-p) (r-p))

def parallel (n : ℕ) (p q r s : V) : Bool :=
  let w := Quadratic.cross n (q-p) (s-r)
  decide (w.1 = 0) && decide (w.2 = 0)

end Poly.Winding
