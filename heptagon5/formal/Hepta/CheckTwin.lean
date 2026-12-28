module

/-! A single check modulo a prime containing the 84th roots. Slots
(0,a,b | 0,c) or (0,a,b,c | 0) have a pair agreeing on seventh
powers, chosen at (0,a) or at (0,c) in the smaller class. -/

@[expose] public section
namespace Hepta.RotBound

structure Code where
  a : Nat
  b : Nat
  c : Nat

def power (a k : Nat) := 14^(a*k%84) % 10333

def Code.top (w : Code) (f : Bool) (k : Nat) :=
  1 + power w.a k + power w.b k + if f then power w.c k else 0

def Code.bot (w : Code) (f : Bool) (k : Nat) :=
  1 + if f then 0 else power w.c k

def Code.neg (w : Code) : Code := ⟨84-w.a,84-w.b,84-w.c⟩

def Code.atK (w : Code) (f : Bool) (k : Nat) :=
  (w.top f k * w.neg.top f k)%10333 == (w.bot f k * w.neg.bot f k)%10333

def Code.test (w : Code) (f : Bool) (d : Nat) : Bool :=
  if d % 2 == 1 then false else
  let z := fun i => (d % i == 0) && w.atK f (d/i)
  !(z 4) && !(z 3 && z 6) &&
    (if z 42 then !(z 21) && !(z 28) else !(z 21 && z 28))

def Code.ann (w : Code) (n : Nat) :=
  (w.a*n%84 == 0) && (w.b*n%84 == 0) && (w.c*n%84 == 0)

def Code.pass (w : Code) (f : Bool) : Bool :=
  if w.ann 42 then w.ann 21 || w.test f 42 else w.test f 84

def check (a b c : Nat) :=
  Code.pass ⟨a,b,c⟩ false && Code.pass ⟨a,b,c⟩ true && Code.pass ⟨b,c,a⟩ false

def each (p : Nat → Bool) := (List.range 84).all p
def batch (i : Nat) := each (fun b => each (check (12*i) b))

end Hepta.RotBound
