module
public import Hepta.OffTicket

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


inductive Plan where
  | one (i : ℕ)
  | two (i j : ℕ)
  | cut (d : Dim) (a b : Plan)
  | split (a b : Plan)

abbrev Index (s : ℕ) := Array (Option (Ticket s))

def Plan.check {s : ℕ} (v : Index s) : Plan → Segment → Crate → Bool
  | .one i,u,w =>
    match v[i]?.join with
    | some a => a.solo u w
    | none => false
  | .two i j,u,w =>
    match v[i]?.join,v[j]?.join with
    | some a,some b => a.duo u w b
    | _,_ => false
  | .cut d a b,u,w => check v a u (w.cut d false) && check v b u (w.cut d true)
  | .split a b,u,w => check v a u.left w && check v b u.right w

structure Certificate where
  scripts : Array Script
  refs : Array (ℕ × Segment)
  plan : Plan

def Certificate.index (s : ℕ) (b : Certificate) : Index s :=
  let a := b.scripts.map Script.verify
  b.refs.map fun (i,u) => (a[i]?.join).map (Checked.apply s u)

def Certificate.check (s : ℕ) (b : Certificate) :=
  b.plan.check (b.index s) Segment.first wide

variable {s : ℕ} {L : Layout 7} {F : Model L} {t : Param4} {x : ℝ}
    (f : Actual s F ρ t x)
include f

theorem Plan.sound {v : Index s} {p : Plan} {u : Segment} {w : Crate}
    (hw : w.has t) (hx : u.contains x) (hp : p.check v u w) : False := by
  induction p generalizing u w with
  | one i =>
    rw [check] at hp
    split at hp
    · exact Ticket.solo_ok f hw hx hp
    · contradiction
  | two i j =>
    rw [check] at hp
    split at hp
    · exact Ticket.duo_ok f hw hx hp
    · contradiction
  | cut d _ _ ha hb =>
    rw [check,Bool.and_eq_true] at hp
    rcases Crate.cover hw d with h|h
    · exact ha h hx hp.1
    · exact hb h hx hp.2
  | split _ _ ha hb =>
    rw [check,Bool.and_eq_true] at hp
    rcases Segment.cover hx with h|h
    · exact ha hw h hp.1
    · exact hb hw h hp.2

theorem Certificate.sound {b : Certificate} (hx : Segment.first.contains x)
    (hc : b.check s) : False :=
  Plan.sound f (Crate.wide f.box) hx hc

end Hepta.Offset

