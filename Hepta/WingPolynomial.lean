module
public import Hepta.WingShape

@[expose] public section
namespace Hepta.Pack.Wing
open Complex Q42 Jet Diagram
open scoped ComplexConjugate


namespace Plan
variable (s : Plan)

def inverse (j : ℕ) (v : V) : V := mult (.num (s.r.rate j)) (adj s.row j v)
def solve (j : ℕ) (v : V) : V :=
  if s.row.active j then pair 0 (v false * .num (s.r.rate j)) else s.inverse j v
def start (j : ℕ) := s.inverse j (pair 1 1)
def linear := left s.row (s.lin+1) (applyP s.row s.lin 1 0 (s.start s.lin))
def square :=
  let j := s.quad
  let x := s.start j
  let y := -s.inverse (j+1) (applyP s.row j 1 0 x)
  left s.row (j+2) (applyP s.row (j+1) 1 0 y + mult (reciprocal 1) (applyP s.row j 2 0 x))

def wingStep (j : ℕ) (a b : V) :=
  -s.solve (j+1) (applyP s.row j 1 0 a + applyP s.row (j+2) 0 1 b)

def wingForm (j : ℕ) (a b c : V) :=
  left s.row (j+2) (
    (applyP s.row (j+1) 1 0 (s.wingStep j a b) +
    applyP s.row (j+3) 0 1 (s.wingStep (j+2) b c)) +
    (mult (reciprocal 1) (applyP s.row j 2 0 a) + applyP s.row (j+2) 1 1 b +
     mult (reciprocal 1) (applyP s.row (j+4) 0 2 c)))
end Plan
namespace Checked
variable {s : Plan} {L : Layout 7} {z : ℂ} {h : Pose L z s.row} (a : Checked s h)
include a

theorem inverse {j} (hj : s.row.active j=false) (v : V) :
    readV z (shifts L) (s.inverse j v) = (h.diag.base j).inv (readV z (shifts L) v) := by
  have he := a.rate j
  rw [hj,ite_eq_right (by decide)] at he
  rw [Plan.inverse,read_mult,Term.ev_num,Read.adj_eq h,eq_inv_of_mul_eq_one_left he]
  rfl

theorem solve (j) (v : V) :
    readV z (shifts L) (s.solve j v) = (h.diag.base j).solve (readV z (shifts L) v) := by
  cases hj : s.row.active j
  · rw [Plan.solve,hj,ite_eq_right (by decide),Panel.solve,ite_eq_right (a.no hj)]
    exact a.inverse hj v
  have he := a.rate j
  rw [ite_eq_left hj] at he
  rw [Plan.solve,ite_eq_left hj,Panel.solve,ite_eq_left (a.yes hj).1,read_pair,Term.ev_zero,
    Term.ev_mul,Term.ev_num,eq_inv_of_mul_eq_one_left he,div_eq_mul_inv]
  rfl

theorem start {j} (hj : s.row.active j=false) :
    readV z (shifts L) (s.start j) = h.diag.initial j := by
  rw [Plan.start,a.inverse hj,read_pair]; rfl

theorem begin_pair : s.linear.ev z (shifts L)=0 ∧ s.square.ev z (shifts L)=0 := by
  have he := a.shape
  simp only [Plan.shape,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨_,l0,_,q0,q1,_⟩ := he
  constructor
  · rw [Plan.linear,Read.left_eq h,Read.act h,a.start l0]
    exact a.moments.1
  simp only [Plan.square,Read.left_eq h,read_add,Read.act h,read_neg,a.inverse q1,a.start q0,
    read_mult,rec_ev]
  rw [show ((1:ℕ):ℂ)+1=2 by norm_num]
  exact a.moments.2

theorem step (j) (u v) : readV z (shifts L) (s.wingStep j u v) =
    h.diag.pivotStep j (readV z (shifts L) u) (readV z (shifts L) v) := by
  rw [Plan.wingStep,read_neg,a.solve,read_add,Read.act h,Read.act h]
  rfl

theorem entry (j) (u v w) : (s.wingForm j u v w).ev z (shifts L) =
    h.diag.residualAt j (readV z (shifts L) u) (readV z (shifts L) v) (readV z (shifts L) w) := by
  simp only [Plan.wingForm,Read.left_eq h,read_add,Read.act h,a.step,read_mult,rec_ev]
  rw [show ((1:ℕ):ℂ)+1=2 by norm_num]
  rfl

end Checked
end Hepta.Pack.Wing

