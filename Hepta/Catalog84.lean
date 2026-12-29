module
public import Hepta.Mac337

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

structure Trio where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

/-- Singletons and pairs are indexed by the first of the three or five
levels used to eliminate adjacent first derivatives. -/
structure Job where
  w : Trio
  singles : List ℕ
  contact : ℕ
  doublet : ℕ
  edge : ℕ
  deriving DecidableEq

def jobs : List Job := [
  ⟨⟨1,21,29⟩,[0,5,8,12,20,36],34,24,21⟩,
  ⟨⟨3,7,35⟩,[2,18,26,30,33,38],7,12,63⟩,
  ⟨⟨1,21,71⟩,[0,8,12,20,32,36],0,24,21⟩,
  ⟨⟨1,29,63⟩,[0,8,12,20,32,36],0,24,21⟩,
  ⟨⟨3,7,77⟩,[2,6,18,26,30,38],0,12,63⟩,
  ⟨⟨3,49,77⟩,[2,6,18,26,30,38],0,12,63⟩]

def wt (n : ℕ) := 37^(n%84)%337
def phase (c : Bool) (a j : ℕ) := wt ((if c then 83 else 1)*a*j)

namespace Trio
def val (w : Trio) : Fin 3 → ℕ := ![w.a,w.b,w.c]

def top (w : Trio) (c : Bool) (j : ℕ) :=
  1+phase c w.a j+phase c w.b j+phase c w.c j

def det (w : Trio) (j : ℕ) := (w.top false j*w.top true j + 336)%337

def mixed (w : Trio) (j : ℕ) : Bool :=
  let x := fun c => 1+phase c w.a j+phase c w.b j
  let y := fun c => 1+phase c w.c j
  (x false*x true)%337 == (y false*y true)%337

def wide (w : Trio) : Bool := !(w.a%14 == w.b%14 && w.a%14 == w.c%14)

def triangle (w : Trio) := (w.top false 14)%337 == 1

def join (w : Trio) := (phase false w.a 7 + phase false w.b 7)%337 == phase false w.c 7

def matches3 (w : Trio) (a b c : ℕ) : Bool := w.a == a && w.b == b && w.c == c

def covers (u w : Trio) (k : ℕ) : Bool :=
  let a := k*w.a%84
  let b := k*w.b%84
  let c := k*w.c%84
  u.matches3 a b c || u.matches3 a c b || u.matches3 b a c ||
    u.matches3 b c a || u.matches3 c a b || u.matches3 c b a

def known (u : Trio) := jobs.any fun r =>
  (List.range 84).any fun k => decide (Nat.Coprime k 84) && u.covers r.w k

def check (u : Trio) : Bool :=
  !u.wide || ((!(u.join && u.mixed 2 && u.mixed 10)) &&
     (!(u.triangle && (u.det 2 == 0 || u.det 4 == 0)) || u.known))

end Trio
def audit (i : ℕ) := (List.range 42).all fun j => (List.range 42).all fun k =>
  Trio.check ⟨2*i+1,2*j+1,2*k+1⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem test0 : audit 0 = true := by decide +kernel

end Hepta.Q84

