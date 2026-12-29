module
public import Hepta.PetalLogic

@[expose] public section
namespace Hepta.Gap

structure Site where
  i : ℤ
  j : ℤ
  deriving DecidableEq

structure Col where
  pt : Site
  b : Bool
  deriving DecidableEq

def origin : Site := ⟨0,0⟩

def Site.go (p : Site) (b : Bool) (k : ℕ) : Site :=
  let e := if b then (-1:ℤ) else 1
  if k=0 then ⟨p.i+e,p.j⟩ else if k=1 then ⟨p.i,p.j+e⟩ else p

def Col.arm (u : Col) (k : ℕ) := u.pt.go u.b k

def source (p : Site) (b : Bool) (k : ℕ) : Col := ⟨p.go (!b) k,b⟩

def refer (C : List Col) (r : ℕ) : Site :=
  if r=0 then origin else
    match C[(r-1)/3]? with
    | none => origin
    | some u => u.arm ((r-1)%3)

def clash (C : List Col) (r s t : ℕ) : Bool :=
  match C[0]?,C[r]? with
  | some u,some v => u.b==v.b && s<3 && t<3 && s != t && decide (u.arm s=v.arm t)
  | _,_ => false

def banned (p : Site) : Prop :=
  ¬ 3∣p.i-p.j ∨ (p.i=0 ∧ p.j.natAbs=3) ∨ (p.j=0 ∧ p.i.natAbs=3) ∨
  (p.i= -p.j ∧ p.i.natAbs=3) ∨
  (1≤p.i.natAbs ∧ p.i.natAbs≤3 ∧ (p.i=p.j ∨ p.j= -2*p.i)) ∨
  (1≤p.j.natAbs ∧ p.j.natAbs≤3 ∧ p.i= -2*p.j)

instance (p : Site) : Decidable (banned p) := by unfold banned;infer_instance

/-- The expression a*x+b*y+c*s+d is positive (strict=true) or nonnegative. -/
structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  strict : Bool
  deriving DecidableEq

def start : List Row := [⟨1,0,0,0,true⟩,⟨-2,1,0,0,true⟩,⟨1,-2,0,1,true⟩,
    ⟨0,0,1,0,true⟩,⟨0,0,-1,2,true⟩]

def Row.nil : Row := ⟨0,0,0,0,false⟩
def Row.plus (p q : Row) : Row :=
  ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.strict || q.strict⟩

def Row.weight (p : Row) (n : ℕ) : Row :=
  ⟨n*p.a,n*p.b,n*p.c,n*p.d,p.strict && 0<n⟩

def low (p : Site) (k : ℤ) : Row := ⟨-7*p.i,-7*p.j,1,7*k-2,false⟩
def high (p : Site) (k : ℤ) : Row := ⟨7*p.i,7*p.j,-1,-7*k,false⟩
def on (p : Site) (k : ℤ) : Row := ⟨p.i,p.j,0,-k,false⟩
def off (p : Site) (k : ℤ) : Row := ⟨-p.i,-p.j,0,k,false⟩

abbrev SumCode := List (ℕ × ℕ)

def total (H : List Row) : SumCode → Row
  | [] => Row.nil
  | (i,n)::t => ((H.getD i Row.nil).weight n).plus (total H t)

def impossible (r : Row) := r.a==0 && r.b==0 && r.c==0 &&
    (decide (r.d<0) || (r.d==0 && r.strict))

def bound (r : Row) (n : ℕ) (t : Row) := 0<n && r=t.weight n

inductive Tree where
  | collide (r s t : ℕ)
  | deny (u : SumCode)
  | ban (p : Site) (k : ℤ) (m : ℕ) (u : SumCode) (n : ℕ) (v : SumCode)
  | pick (r : ℕ) (b : Bool) (v w u : Tree)
  | cut (r : ℕ) (k : ℤ) (v w u : Tree)

def Tree.check : Tree → List Col → List Row → Bool
  | .collide r s t,C,_ => clash C r s t
  | .deny u,_,H => impossible (total H u)
  | .ban p k m u n v,_,H =>
      decide (banned p) && bound (total H u) m (on p k) && bound (total H v) n (off p k)
  | .pick r b v w u,C,H =>
    let p := refer C r
    v.check (source p b 0::C) H && w.check (source p b 1::C) H && u.check (source p b 2::C) H
  | .cut r k v w u,C,H =>
    let p := refer C r
    v.check C (low p k::H) && w.check C (high p k::H) &&
      (decide (banned p) || u.check C (on p k::off p k::H))

end Hepta.Gap

