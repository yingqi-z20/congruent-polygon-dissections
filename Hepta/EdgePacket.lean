module
public import Hepta.Launch
public import Hepta.MixedRows

@[expose] public section
noncomputable section
namespace Hepta.Q42.Pose
open Jet Finset WeightMoment Rot
open scoped ComplexConjugate
variable {L : Layout 7} {z : ℂ} {w : Run} (h : Pose L z w)

def origin35 (L : Layout 7) := coeff L 1 35
def plus36 (L : Layout 7) := (2:ℂ)⁻¹ • coeff L 2 36
def minus34 (L : Layout 7) := readAt L (mixed 1) 34
def input33 (L : Layout 7) := readAt L (mixed 0) 33
def mass7 : ℂ := (root 7 - 1) * 14

theorem mass_ne : mass7 ≠ 0 := mul_ne_zero r_ne (by norm_num)

theorem central35 : (h.diag.base 35).act (origin35 L) = duo mass7 mass7 := by
  rw [Diagram.base,← h.diag.as_panel h.axis]
  funext b
  have hh := (eval_first h.realizes 35 b).trans (rhs_first (by decide) ⟨17,rfl⟩)
  simpa [origin35,duo,Diagram.term,h.step,mass7] using hh

theorem forward36 : (h.diag.base 36).act (plus36 L) +
    (h.diag.panel 35 1 0).act (origin35 L) = 0 := by
  rw [plus36,origin35,map_smul,Diagram.base,← h.diag.as_panel h.axis,← h.diag.as_panel h.axis]
  funext b
  have hh := (eval_second h.realizes 35 b).trans (rhs_second (by decide))
  apply Eq.trans _ (show _ = (0:Duo) b from (congrArg ((2:ℂ)⁻¹ * ·) hh).trans (mul_zero _))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Diagram.term,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [h.step,h.shift,pow_zero,pow_one,show 35+1=36 from rfl]
  ring

theorem forward37 :
    (h.diag.base 37).act ((6:ℂ)⁻¹ • coeff L 3 37) +
    ((h.diag.panel 36 1 0).act (plus36 L) +
    (2:ℂ)⁻¹ • (h.diag.panel 35 2 0).act (origin35 L)) = 0 := by
  rw [plus36,origin35,map_smul,map_smul,Diagram.base,← h.diag.as_panel h.axis,
      ← h.diag.as_panel h.axis,← h.diag.as_panel h.axis]
  funext b
  have hh := (eval_third h.realizes 35 b).trans (rhs_zero (by decide) _)
  apply Eq.trans _ (show _ = (0:Duo) b from (congrArg ((6:ℂ)⁻¹ * ·) hh).trans (mul_zero _))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Diagram.term,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [h.step,h.shift,pow_zero,pow_one,show 35+1=36 from rfl,show 35+2=37 from rfl]
  ring

theorem input_zero (hd : (h.diag.base 33).det ≠ 0) : input33 L = 0 := by
  apply Panel.eq_zero _ hd
  rw [Diagram.base,← h.diag.as_panel h.axis]
  funext b
  simpa [input33,Diagram.term,h.step] using eval_01 h.realizes b

theorem backward34 (hd : (h.diag.base 33).det ≠ 0) :
    (h.diag.base 34).act (minus34 L) + (h.diag.panel 35 0 1).act (origin35 L) = 0 := by
  rw [minus34,origin35,Diagram.base,← h.diag.as_panel h.axis,← h.diag.as_panel h.axis]
  funext b
  have hh := eval_11 h.realizes b
  have he := h.input_zero hd
  unfold input33 at he
  rw [Pi.add_apply,Diagram.term,Diagram.term,← sum_add_distrib,Pi.zero_apply,← hh]
  refine sum_congr rfl fun i _ => ?_
  simp only [he,h.step,h.shift,pow_zero,pow_one,Pi.zero_apply]
  ring

theorem cross35 (hd : (h.diag.base 33).det ≠ 0) :
    (h.diag.base 35).act ((2:ℂ)⁻¹ • readAt L (mixed 2) 35) +
    (((h.diag.panel 34 1 0).act (minus34 L) + (h.diag.panel 36 0 1).act (plus36 L)) +
      (h.diag.panel 35 1 1).act (origin35 L)) =
    ((2:ℂ)⁻¹ * face (mixed 2) 35 / mass7) • duo mass7 mass7 := by
  rw [minus34,plus36,origin35,map_smul,map_smul,Diagram.base,← h.diag.as_panel h.axis,
    ← h.diag.as_panel h.axis,← h.diag.as_panel h.axis,← h.diag.as_panel h.axis]
  funext b
  have he := h.input_zero hd
  unfold input33 at he
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Diagram.term,mul_sum,← sum_add_distrib,
    duo,ite_self,div_mul_cancel₀ _ mass_ne]
  rw [← eval_21 h.realizes b,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [he,h.step,h.shift,pow_zero,pow_one,Pi.zero_apply]
  ring

end Hepta.Q42.Pose

