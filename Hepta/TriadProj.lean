module
public import Hepta.TriadPanel

@[expose] public section
noncomputable section
namespace Hepta.Triad
open Complex Jet
open scoped ComplexConjugate


namespace Model

theorem project {p : ℂ} {u w : Duo}
    (hw : (Panel.mk 1 1).act w + (Panel.mk p 0).act u = 0) :
    p * u false - conj p * u true = 0 := by
  have h := congrFun hw false
  have k := congrFun hw true
  simp only [Pi.add_apply,Pi.zero_apply,Panel.act_false,Panel.act_true,map_one,map_zero] at h k
  linear_combination h-k

variable (M : Model)
def v (j : ℕ) := if j%3=1 then (M.a:ℂ)^j else conj ((M.a:ℂ)^j)
def P (r : ℂ) := M.B*r^2+(M.T+conj M.T)*r+conj M.B

variable {M} {u w y : ℕ → Duo} (h : M.diagram.Strand u w y)
include h

theorem vanish {j : ℕ} (hj : j%3=0) : u j = 0 := by
  have e := h.zero j
  rw [M.diagram.as_panel M.axis] at e
  exact Panel.eq_zero _ (M.plain hj) e

theorem opposite (j : ℕ) : u j true = -u j false := by
  by_cases hj : j%3=0
  · simp [vanish h hj]
  have e := congrFun (h.zero j) false
  rw [M.diagram.as_panel M.axis,M.block,M.split hj,Panel.act_false,Pi.zero_apply] at e
  linear_combination e

theorem balance {j : ℕ} (hu : u j false ≠ 0) :
    M.T + conj M.T + M.v j * M.B + conj (M.v j) * conj M.B = 0 := by
  have hj : j%3≠0 := fun hj => hu (by rw [vanish h hj,Pi.zero_apply])
  rcases (by omega : j%3=1 ∨ j%3=2) with h1|h2
  · have e := h.one j
    simp only [M.diagram.as_panel M.axis,M.block,M.split (j:=j+1) (by omega),
      M.direct h1,vanish h (j:=j+2) (by omega),map_zero,add_zero] at e
    have k := project e
    rw [opposite h,map_add,map_mul] at k
    rw [v,ite_eq_left h1]
    apply mul_right_cancel₀ hu
    rw [zero_mul]
    linear_combination k
  · have e := h.one (j-2)
    rw [show j-2+2=j by omega] at e
    simp only [M.diagram.as_panel M.axis,M.block,M.split (j:=j-2+1) (by omega),
      M.inverse h2,vanish h (j:=j-2) (by omega),map_zero,zero_add] at e
    have k := project e
    rw [opposite h,map_add,map_mul,starRingEnd_self_apply,starRingEnd_self_apply] at k
    rw [v,ite_eq_right (by omega),starRingEnd_self_apply]
    apply mul_right_cancel₀ hu
    rw [zero_mul]
    linear_combination k

theorem root_of_active {j : ℕ} (hu : u j false ≠ 0) : M.P (M.v j) = 0 := by
  have hv : M.v j * conj (M.v j) = 1 := by
    unfold v
    split
    · exact M.unit j
    rw [starRingEnd_self_apply,mul_comm,M.unit]
  unfold P
  linear_combination (M.v j) * balance h hu - conj M.B * hv

end Model
end Hepta.Triad

