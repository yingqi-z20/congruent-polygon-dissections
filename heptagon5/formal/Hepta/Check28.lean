module

/-! Arithmetic for the order 28 certificate.  The natural number
expressions are reduced by the Lean kernel.  Their interpretation in
the two finite fields is proved separately. -/

@[expose] public section
namespace Hepta.Q28

structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R

def Mat.mulN (x y : Mat Nat) : Mat Nat :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩

/-- Trace of the product in reverse chronological order. -/
def traceN (v w x y : Mat Nat) :=
  let r := w.mulN v
  let s := y.mulN x
  s.a*r.a+s.b*r.c+s.c*r.b+s.d*r.d

def rtN (n : Nat) := 7^(n%7)%29

def makeN (A U B B' C : Nat) : Mat Nat :=
  ⟨U*A+28*(C*C),U*B,28*(B'*A),28*(B'*B)⟩

def stepN (x y z t b b' c h : Nat) :=
  makeN (1+rtN (x+h)+rtN (y+3*h)) (1+rtN (z+6*h)+rtN (t+4*h))
     (rtN b) (rtN b') (rtN c)

def rawN (a b c d e f h : Nat) :=
  traceN
    (stepN (a+2*b) (c+2*d) (2*a+b) (2*c+d) e (2*e) (3*f) h)
    (stepN (2*a+6*b) (2*c+6*d) (6*a+2*b) (6*c+2*d) (2*e) (6*e) f h)
    (stepN (6*a+5*b) (6*c+5*d) (5*a+6*b) (5*c+6*d) (6*e) (5*e) (4*f) h)
    (stepN (5*a+b) (5*c+d) (a+5*b) (c+5*d) (5*e) e (6*f) h)

def badN (a b c d e f h : Nat) : Nat :=
  if (rawN a b c d e f h)%29 == 2 then 1 else 0

def number (p : Nat → Nat) : Nat := p 0+p 1+p 2+p 3+p 4+p 5+p 6

def valid (a b c d e f : Nat) : Bool :=
  (a+b+c+d+e+f == 0) || Nat.ble (number (badN a b c d e f)) 3

def all7 (p : Nat → Bool) := p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6

def group (a b c : Nat) := all7 fun d => all7 fun e => all7 (valid a b c d e)

end Hepta.Q28

