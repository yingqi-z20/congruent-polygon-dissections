module
public import Hepta.MixMarch

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42

structure Steps (x y : ℝ) : Prop where
  flip : M.rev=true
  xp : 0<x
  yp : 0<y
  ha : tick x=M.a
  hb : tick (-y)=M.b

variable {x y : ℝ}
open Real (pi)

theorem tick_arg {v : ℝ} (hl : -1/2<v) (hu : v≤1/2) : (tick v:ℂ).arg=v*(2*pi) := by
  rw [tc,cis,arg_exp_mul_I]
  apply (toIocMod_eq_self Real.two_pi_pos).mpr
  have hl' := mul_lt_mul_of_pos_right hl (by positivity : 0<2*pi)
  have hu' := mul_le_mul_of_nonneg_right hu (by positivity : 0≤2*pi)
  constructor <;> linarith

theorem Steps.thin {M : Hub} (h : M.Steps x y) (hs : x+y<2/21) : M.width < pi/5 := by
  have hx := h.xp
  have hy := h.yp
  rw [width,← h.ha,← h.hb,tick_arg (by linarith) (by linarith),
    tick_arg (by linarith) (by linarith),max_lt_iff,abs_lt,abs_lt]
  have := Real.pi_pos
  have hv := mul_lt_mul_of_pos_right hs this
  have ha := mul_pos hx this
  have hb := mul_pos hy this
  constructor <;> constructor <;> linarith

def track (h : M.Steps x y) (d : Circle) : Mix.Line x y where
  P t := M.q w g (d*tick t) false
  N t := M.q w g (d*tick t) true
  J t := M.occ w g (d*tick t)
  cap _ := M.occ_bound _ _ _
  left t := by
    rw [occ,h.flip,tick_sub,h.ha,show t+y=t-(-y) by ring,tick_sub,h.hb,
      ← mul_div_assoc,← mul_div_assoc]
  right t := by
    rw [M.balance,h.flip,Bool.not_true,tick_add,h.ha,sub_eq_add_neg,tick_add,h.hb,
      ← mul_assoc,← mul_assoc]

theorem near_top (h : M.Steps x y) (hs : x+y<2/21) (d : Circle)
    (he : M.occ w g d=1) :
    ∃ t : ℝ, -1/5<t ∧ t<1/5 ∧ M.q w g (d*tick t) false=1 := by
  let D := M.track w g h d
  have hp : D.J 0=1 := by simpa [D,track,tick_zero] using he
  obtain ⟨t,hl,hu,hv⟩ := D.nearby h.xp h.yp hp
  exact ⟨t,by linarith [h.yp],by linarith [h.xp],hv⟩

end Hepta.Mirror.Hub

