module
public import Hepta.WingPolynomial

@[expose] public section
namespace Hepta.Pack.Wing
open Complex Q42 Jet Diagram
open scoped ComplexConjugate


inductive Branch where
  | wideL | wideR | free | acrossC | acrossD | backC | backD | dual | ca | cb | cd
  deriving DecidableEq

namespace Plan
variable (s : Plan)
def aa (j) := s.wingForm j 0 (right s.row (j+2)) 0
def ab (j) := s.wingForm j 0 0 (right s.row (j+4))
def ba (j) := s.wingForm (j+2) (right s.row (j+2)) 0 0
def bb (j) := s.wingForm (j+2) 0 (right s.row (j+4)) 0
def full (j) := [s.aa j,s.ab j,s.ba j,s.bb j]
def minor (j) := s.aa j * s.bb j - s.ab j * s.ba j

def up := left s.row (s.b.t+5) (applyP s.row (s.b.t+4) 1 0 (right s.row (s.b.t+4)))
def down := left s.row (s.b.t+4) (applyP s.row (s.b.t+5) 0 1 (right s.row (s.b.t+5)))
def addend := s.wingForm (s.b.t+3) 0 (right s.row (s.b.t+5)) 0
def across := [s.up,s.ab s.b.t,s.aa s.b.t]
def back := [s.down,s.ba s.b.t,s.aa s.b.t]
def minors := [s.minor s.b.l,s.minor s.b.r]
def middle := s.full s.b.c ++ s.minors

def extras : Branch → List Term
  | .wideL => s.full s.b.l
  | .wideR => s.full s.b.r
  | .free => [s.up,s.down,s.ab s.b.t,s.aa s.b.t]
  | .acrossC => s.across ++ s.full s.b.c
  | .acrossD => s.across ++ s.minors
  | .backC => s.back ++ s.full s.b.c
  | .backD => s.back ++ s.minors
  | .dual => [s.up,s.down,s.addend,s.minor s.b.t]
  | .ca => [s.up] ++ s.middle
  | .cb => [s.down] ++ s.middle
  | .cd => [s.aa s.b.t] ++ s.middle
def system (i) := [s.linear,s.square] ++ s.extras i
end Plan
namespace Checked
variable {s : Plan} {L : Layout 7} {z : ℂ} {h : Pose L z s.row} (a : Checked s h)
include a

theorem full {j} (p : h.diag.PairWindow j) : Valid z (shifts L) (s.full j) ↔ (h.diag.relay j).vanishes := by
  simp only [Plan.full,Plan.aa,Plan.ab,Plan.ba,Plan.bb,Valid,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq,a.entry,read_zero,Read.R h,
    h.diag.reg_eq p.r1 p.r3,h.diag.reg_eq (j:=j+2) p.r3 p.r5]
  rfl

theorem minor {j} (p : h.diag.PairWindow j) : (s.minor j).ev z (shifts L) = (h.diag.relay j).det := by
  simp only [Plan.minor,Plan.aa,Plan.ab,Plan.ba,Plan.bb,Term.ev_sub,Term.ev_mul,a.entry,
    read_zero,Read.R h,h.diag.reg_eq p.r1 p.r3,h.diag.reg_eq (j:=j+2) p.r3 p.r5]
  rfl

omit a in
theorem up (h : Pose L z s.row) : s.up.ev z (shifts L) = (h.diag.joint s.b.t).a := by
  rw [Plan.up,Read.left_eq h,Read.act h,Read.R h]
  rfl
omit a in
theorem down (h : Pose L z s.row) : s.down.ev z (shifts L) = (h.diag.joint s.b.t).b := by
  rw [Plan.down,Read.left_eq h,Read.act h,Read.R h]
  rfl

theorem c : (s.ab s.b.t).ev z (shifts L) = (h.diag.joint s.b.t).c := by
  rw [Plan.ab,a.entry,read_zero,Read.R h,h.diag.reg_eq a.sectors.wing.r1 a.sectors.wing.r3]
  rfl
theorem d : (s.aa s.b.t).ev z (shifts L) = (h.diag.joint s.b.t).d := by
  rw [Plan.aa,a.entry,read_zero,Read.R h,h.diag.reg_eq a.sectors.wing.r1 a.sectors.wing.r3]
  rfl
theorem e : (s.ba s.b.t).ev z (shifts L) = (h.diag.joint s.b.t).e := by
  rw [Plan.ba,a.entry,read_zero,Read.R h]
  rfl
theorem f : (s.bb s.b.t).ev z (shifts L) = (h.diag.joint s.b.t).f := by
  rw [Plan.bb,a.entry,read_zero,Read.R h]
  rfl
theorem t : s.addend.ev z (shifts L) = (h.diag.joint s.b.t).t := by
  rw [Plan.addend,a.entry,read_zero,Read.R h]
  rfl
theorem det : (s.minor s.b.t).ev z (shifts L) = (h.diag.joint s.b.t).det := by
  rw [Plan.minor,Term.ev_sub,Term.ev_mul,Term.ev_mul,a.c,a.d,a.e,a.f]
  rfl

end Checked
end Hepta.Pack.Wing

