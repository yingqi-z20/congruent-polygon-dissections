module
public import Hepta.HighPair

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

variable {u w y : ℕ → Duo} {T : Submodule ℂ (Profile M.F.m)}

theorem component_eq (ha : M.F.D.agrees j) (v : Duo) :
    M.D.term j 0 0 v false =
    (M.power j + M.center j true)*v false +
    conj (M.power j + M.center j true)*v true := by
  have hf := M.rows j false
  have ht := M.rows j true
  rw [swapConj_false,M.coincide.mp ha] at hf
  rw [swapConj_true] at ht
  rw [M.D.as_panel M.axis,Panel.act_false,← Diagram.base,M.D.plain_panel]
  rw [hf,← ht,conj_conj]

def ratio (j : ℕ) := if M.rev then M.power j else M.power j ^ 2

theorem reflected (ha : M.F.D.agrees j) {v : Duo} (hz : M.D.term j 0 0 v = 0) :
    v true= -(M.ratio j)*v false := by
  have he := congrFun hz false
  rw [M.component_eq ha,Pi.zero_apply] at he
  have hn : conj (M.power j + M.center j true) ≠ 0 := by
    rw [← M.rows,swapConj_true,conj_conj]
    exact M.pivot (M.F.agree_singular ha)
  apply mul_left_cancel₀ hn
  rw [eq_neg_of_add_eq_zero_right he]
  cases hv : M.rev
  · simp only [ratio,hv,Bool.false_eq_true,ite_false,center,ite_true,add_zero]
    linear_combination M.power j * v false * M.unit j
  simp only [ratio,hv,ite_true,center,map_add,map_one]
  linear_combination v false * M.unit j

theorem shifted (j p q : ℕ) (v : Duo) :
    M.D.term j p q v false - (M.c:ℂ)^(p+q)*M.D.term j 0 0 v false =
    M.power j * (M.t^p * conj M.t^q - (M.c:ℂ)^(p+q)) * v false +
    conj (M.power j) * (conj M.t^p * M.t^q - (M.c:ℂ)^(p+q)) * v true := by
  simp only [Diagram.term,Fin.sum_univ_five,M.phase,M.shift]
  simp [g,power,pow_add,inv_eq_conj (Circle.norm_coe _)]
  ring

theorem locked (ha : M.F.D.agrees j) {v : Duo} (hn : v false ≠ 0)
    (hz : M.D.term j 0 0 v = 0) {p q : ℕ} (ht : M.D.term j p q v = 0) :
    M.power j * (M.t^p * conj M.t^q - (M.c:ℂ)^(p+q)) =
      conj (M.power j) * M.ratio j * (conj M.t^p * M.t^q - (M.c:ℂ)^(p+q)) := by
  have he := M.shifted j p q v
  rw [hz,ht,Pi.zero_apply,mul_zero,sub_zero,M.reflected ha hz] at he
  apply mul_right_cancel₀ hn
  linear_combination -he

end Hepta.Mirror.Hub

