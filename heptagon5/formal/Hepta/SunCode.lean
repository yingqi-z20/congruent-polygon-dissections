module
public import Hepta.MixData

@[expose] public section
namespace Hepta.Sun
open Gap Mix.Play


def pole (u : Col) : Site := if u.b then ⟨-u.pt.i,-u.pt.j⟩ else u.pt
def close (p : Site) := decide (p=origin ∨ p=⟨-1,0⟩ ∨ p=⟨0,-1⟩)
def width (u : Col) : ℤ := if close (pole u) then 3 else 4

/-- Lower and upper tests on 14(coord(pole u) - s). -/
def ge (u : Col) (n : ℤ) : Row :=
  ⟨14*(pole u).i,14*(pole u).j,-14,width u-14*n,true⟩
def le (u : Col) (n : ℤ) : Row :=
  ⟨-14*(pole u).i,-14*(pole u).j,14,width u+14*n,true⟩

def diff (p q : Site) : Site := ⟨p.i-q.i,p.j-q.j⟩
def contrary (p : Row) : Row := ⟨-p.a,-p.b,-p.c,-p.d,!p.strict⟩
def certify (H : List Row) (p : Row) (w : SumCode) := impossible (total (contrary p::H) w)

def many (H : List Row) : List Row → List SumCode → Bool
  | [],_ => true
  | p::t,w::r => certify H p w && many H t r
  | _::_,[] => false

structure Target where
  rows : List Row
  need : List Col

structure Test where
  first : Col
  rows : List Row
  last : List Target

def Test.initial (D : Test) := ge D.first 0::le D.first 0::(Mix.Play.start ++ D.rows)
def win : Request := ⟨32,32⟩
def profile : Scene := ⟨win,win,[],[]⟩

def clash (C : List Col) (H : List Row) (r s t : ℕ) (k : ℤ) (l m : SumCode) :=
  match C[0]?,C[r]? with
  | some u,some v =>
    let p := diff (u.arm s) (v.arm t)
    tag u s==tag v t && s<3 && t<3 && s != t &&
      (decide (u.arm s=v.arm t) || (certify H (on p k) l && certify H (off p k) m))
  | _,_ => false

def arrive (D : Test) (C : List Col) (H : List Row) (k : ℕ) (l : List SumCode) :=
  match D.last[k]? with
  | some v => v.need.all (fun u => u∈C) && many H v.rows l
  | none => false

inductive Proof where
  | deny (u : SumCode)
  | ban (p : Site) (k : ℤ) (l m : SumCode)
  | clash (r s t : ℕ) (k : ℤ) (l m : SumCode)
  | arrive (k : ℕ) (l : List SumCode)
  | pick (r : ℕ) (b : Bool) (u v w : Proof)
  | cut (r : ℕ) (k : ℤ) (u v w : Proof)
  | arc (k : ℤ) (l r : Proof)

def Proof.check (D : Test) : Proof → List Col → List Row → Bool
  | .deny u,_,H => impossible (total H u)
  | .ban p k l m,_,H => decide (forbidden profile p) &&
      certify H (on p k) l && certify H (off p k) m
  | .clash r s t k l m,C,H => Sun.clash C H r s t k l m
  | .arrive k l,C,H => Sun.arrive D C H k l
  | .pick r b u v w,C,H =>
    let p := refer C r
    u.check D (supply p b 0::C) H && v.check D (supply p b 1::C) H &&
      w.check D (supply p b 2::C) H
  | .cut r k u v w,C,H =>
    let p := refer C r
    u.check D C (lower win p k::H) && v.check D C (upper win p k::H) &&
      (decide (forbidden profile p) || w.check D C (on p k::off p k::H))
  | .arc k l r,C,H =>
    match C with
    | [] => false
    | a::t => l.check D (a::t) (le a k::H) && r.check D (a::t) (ge a (k+1)::H)

def Solved (D : Test) := ∃ t : Proof, t.check D [D.first] D.initial

end Hepta.Sun

