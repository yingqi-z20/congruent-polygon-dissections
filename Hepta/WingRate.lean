module
public import Hepta.Quota
public import Hepta.Pieces

@[expose] public section
namespace Hepta.Pack.Wing
open Complex Q42 Jet Diagram
open scoped ComplexConjugate


structure Plan where
  r : Rates
  b : Bands
  lin : ℕ
  quad : ℕ

namespace Plan
variable (s : Plan)
abbrev row := s.r.row
def unitAt (j : ℕ) := (.num (s.r.rate j):Term) *
  (if s.row.active j then amp s.row j 0 0 true false else det s.row j) - 1

def inspect (j : ℕ) : Bool :=
  (s.unitAt j).direct && (!s.row.active j || (det s.row j).direct)

def pairTest (j : ℕ) := decide (s.row.active j=false ∧ s.row.active (j+1)=false ∧
    s.row.active (j+2)=true ∧ s.row.active (j+3)=false ∧ s.row.active (j+4)=true ∧
    s.row.active (j+5)=false ∧ s.row.active (j+6)=false)
def trioTest (j : ℕ) := decide (s.row.active j=false ∧ s.row.active (j+1)=false ∧
    s.row.active (j+2)=true ∧ s.row.active (j+3)=false ∧ s.row.active (j+4)=true ∧
    s.row.active (j+5)=true ∧ s.row.active (j+6)=false ∧ s.row.active (j+7)=false)

def ready := (List.range 42).all s.inspect
def input (j : ℕ) := decide (j=0 ∨ 7 ∣ j ∧ Odd j)
def shape := s.pairTest s.b.c && s.pairTest s.b.l && s.pairTest s.b.r && s.trioTest s.b.t &&
  decide (∀ i : Fin 42, s.row.active i.val=true → i.val ∈ (s.b.modes 42).map (·%42)) &&
  input s.lin && input s.quad &&
  decide (s.row.active s.lin=false ∧ s.row.active (s.lin+1)=true ∧
    s.row.active s.quad=false ∧ s.row.active (s.quad+1)=false ∧ s.row.active (s.quad+2)=true)
end Plan

theorem periodic (w : Run) (j : ℕ) : w.active (j%42) = w.active j := by
  simp [Run.active,mainFreq,Nat.mod_mod_of_dvd _ (show 3 ∣ 42 by decide),
    Nat.mod_mod_of_dvd _ (show 2 ∣ 42 by decide),Nat.mod_mod_of_dvd _ (show 7 ∣ 42 by decide)]

structure Checked (s : Plan) {L : Layout 7} {z : ℂ} (_h : Pose L z s.row) : Prop where
  ok : s.ready
  shape : s.shape

namespace Checked
variable {s : Plan} {L : Layout 7} {z : ℂ} {h : Pose L z s.row} (a : Checked s h)
include a

theorem rate (j) : (s.r.rate j).val z *
    (if s.row.active j then (h.diag.base j).b else (h.diag.base j).det) = 1 := by
  have ht := List.all_eq_true.mp a.ok (j%42) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he := Term.direct_ok h.prim ((Bool.and_eq_true _ _).mp ht).1
  rw [Plan.unitAt,Term.ev_sub,Term.ev_mul,Term.ev_num,Term.ev_one,sub_eq_zero,periodic,
    show s.r.rate (j%42) = s.r.rate j by simp [Rates.rate]] at he
  rw [← h.base_period j]
  split at he <;> rename_i hj
  · rw [Read.block h] at he
    rw [ite_eq_left hj]
    exact he
  · rw [Read.det_eq h] at he
    rw [ite_eq_right hj]
    exact he

theorem yes {j : ℕ} (hj : s.row.active j=true) : h.diag.Singular j := by
  have ht := List.all_eq_true.mp a.ok (j%42) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hg := ((Bool.and_eq_true _ _).mp ht).2
  rw [periodic,hj,Bool.not_true,Bool.false_or] at hg
  have he := Term.direct_ok h.prim hg
  rw [Read.det_eq h,h.base_period] at he
  have hr := a.rate j
  rw [ite_eq_left hj] at hr
  exact ⟨he,right_ne_zero_of_mul_eq_one hr⟩

theorem no {j : ℕ} (hj : s.row.active j=false) : h.diag.Regular j := by
  have hr := a.rate j
  rw [hj,ite_eq_right (by decide)] at hr
  exact right_ne_zero_of_mul_eq_one hr

end Checked
end Hepta.Pack.Wing

