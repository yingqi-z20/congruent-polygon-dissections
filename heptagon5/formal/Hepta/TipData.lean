module
public import Hepta.SunCode

@[expose] public section
namespace Hepta.Tip
open Gap Mix.Play Sun

structure Chart where
  m : ℕ
  marks : List Site
  rows : List Row

structure Entry where
  g : ℕ
  u : Col

def root (g : ℕ) : Entry := ⟨g,⟨origin,false⟩⟩
def Chart.initial (A : Chart) := (List.range A.m).map root
def atIdx (C : List Entry) (i : ℕ) := C[i]?.getD (root 0)
def expand (a : Entry) (s : ℕ) (b : Bool) (k : ℕ) : Entry :=
  ⟨a.g,supply (a.u.arm s) b k⟩

/-- n times the angle minus k turns, with l times the initial direction and an offset d. -/
def line (p : Site) (k n l d : ℤ) (s := false) : Row := ⟨n*p.i,n*p.j,l,d-n*k,s⟩

def meet (a b : Entry) (i j : ℕ) (k : ℤ) :=
  let p := diff (a.u.arm i) (b.u.arm j)
  [on p k,off p k]

def shade (a b : Entry) (k n : ℤ) :=
  let p := diff a.u.pt b.u.pt
  let g := (a.g:ℤ)+b.g
  [on p k,off p k,line a.u.pt n 7 14 (g+1),line a.u.pt n (-7) (-14) (1-g)]

def reach (a : Entry) (i : ℕ) (q : Site) (k n : ℤ) (plus : Bool) :=
  let p := a.u.arm i
  let h : Site := ⟨p.i+q.i,p.j+q.j⟩
  let s : ℤ := if plus then 1 else -1
  let g := (a.g:ℤ)*s
  [line h n (7*s) 0 0,line h n (-7*s) 0 1,
   line p k (7*s) (7*s) g,line p k (-7*s) (-7*s) (1-g)]

def span (a b : Entry) (k n : ℤ) :=
  [line a.u.pt k 1 0 0 true,line b.u.pt n (-1) 0 0 true,
   line (diff a.u.pt b.u.pt) (k-n) (-7) 0 2 true]

def edge (a : Entry) (n : ℤ) :=
  let h := 14*(1-(a.g:ℤ))
  [line a.u.pt n h 0 0 true,line a.u.pt n (-h) 0 1 true]

inductive Check where
  | clash (r s i j : ℕ) (k : ℤ)
  | mirror (r s : ℕ) (k n : ℤ)
  | reach (r i : ℕ) (q : Site) (k n : ℤ) (plus : Bool)
  | span (r s : ℕ) (k n : ℤ)
  | edge (r : ℕ) (n : ℤ)

def Check.pass (A : Chart) (C : List Entry) (H : List Row) (w : List SumCode) : Check → Bool
  | .clash r s i j k =>
    let a := atIdx C r
    let b := atIdx C s
    a.g==b.g && tag a.u i==tag b.u j && i<3 && j<3 && i != j && many H (meet a b i j k) w
  | .mirror r s k n =>
    let a := atIdx C r
    let b := atIdx C s
    a.u.b && b.u.b && many H (shade a b k n) w
  | .reach r i q k n plus =>
    i<3 && decide (q∈A.marks) && many H (Tip.reach (atIdx C r) i q k n plus) w
  | .span r s k n =>
    let a := atIdx C r
    let b := atIdx C s
    a.g==b.g && !a.u.b && !b.u.b && many H (Tip.span a b k n) w
  | .edge r n =>
    let a := atIdx C r
    A.m==3 && !a.u.b && many H (Tip.edge a n) w

inductive Plan where
  | done (t : Check) (w : List SumCode)
  | split (r : Row) (l h : Plan)
  | pick (r i : ℕ) (b : Bool) (l m h : Plan)

def Plan.check (A : Chart) : Plan → List Entry → List Row → Bool
  | .done t w,C,H => t.pass A C H w
  | .split r l h,C,H => l.check A C (r::H) && h.check A C (contrary r::H)
  | .pick r i b l m h,C,H =>
    let a := atIdx C r
    i<3 && l.check A (expand a i b 0::C) H && m.check A (expand a i b 1::C) H &&
      h.check A (expand a i b 2::C) H

def Closed (A : Chart) := ∃ t : Plan, t.check A A.initial A.rows

end Hepta.Tip

