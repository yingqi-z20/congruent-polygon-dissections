module
public import Hepta.TipData

@[expose] public section
namespace Hepta.Tip
open Gap Mix.Play Sun

structure Goal where
  rows : List Row
  want : List Site

abbrev Link := ℕ × ℤ × SumCode × SumCode

def matching (H : List Row) (C : List Col) : List Site → List Link → Bool
  | [],_ => true
  | p::ps,(i,k,l,r)::xs =>
    match C[i]? with
    | none => false
    | some u =>
      let q := diff u.pt p
      !u.b && certify H (on q k) l && certify H (off q k) r && matching H C ps xs
  | _::_,[] => false

def icy (u : Col) (i : ℕ) (n : ℤ) (plus : Bool) :=
  let s : ℤ := if plus then 7 else -7
  [line (u.arm i) n s 0 0 true,line (u.arm i) n (-s) 0 1 true]

inductive Seed where
  | clash (r s t : ℕ) (k : ℤ) (l m : SumCode)
  | cold (i : ℕ) (n : ℤ) (plus : Bool) (l : List SumCode)
  | found (ls : List Link)
  | pick (r : ℕ) (b : Bool) (u v w : Seed)

def Seed.check (G : Goal) : Seed → List Col → Bool
  | .clash r s t k l m,C => Sun.clash C G.rows r s t k l m
  | .cold i n b l,C =>
    match C with
    | [] => false
    | u::_ => i<3 && many G.rows (icy u i n b) l
  | .found ls,C => !G.want.isEmpty && matching G.rows C G.want ls
  | .pick r b u v w,C =>
    let p := refer C r
    u.check G (supply p b 0::C) && v.check G (supply p b 1::C) &&
      w.check G (supply p b 2::C)

def Won (G : Goal) := ∃ t : Seed, t.check G []

end Hepta.Tip

