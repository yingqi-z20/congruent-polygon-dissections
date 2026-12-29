module
public import Hepta.TurnPartner
public import Hepta.Launch

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open WeightMoment

theorem plain_coeff (i) : xy (F.D.coeff i) = ((F.g i).u:ℂ) := F.values i
theorem plain_trans (i) : F.D.trans false i = (F.g i).t := by
  simp [Diagram.trans,Diagram.row,Placement.vec,vect]

theorem fired_step (i j v b) : WeightMoment.value (F.g i) j v b =
    xy (F.D.freq b i) ^ j * v (b ^^ (F.g i).rev) := by
  cases b
  · rw [WeightMoment.value,Diagram.freq,ite_eq_right (by decide),F.plain_coeff]
    rfl
  · rw [WeightMoment.value,Diagram.freq,ite_eq_left rfl,show xy (F.D.coeff i)⁻¹ = conj (xy (F.D.coeff i))
      by rw [xy_conj]; rfl,F.plain_coeff]
    rfl

theorem fired_shift (i b) : swapConj b (F.g i).t = F.D.trans b i := by
  cases b
  · rw [F.plain_trans]; rfl
  rw [Diagram.trans_pair,F.axis,F.plain_trans,Circle.coe_one,mul_one]
  rfl

theorem fire {j} (hj : j = 0 ∨ 7 ∣ j ∧ Odd j) : ∃ v u y, F.D.Fired j v u y := by
  have ht : Second F.g j := by
    rcases hj with rfl|⟨hd,ho⟩
    · exact area_second F.fit
    · exact edge_second F.realizes hd ho
  obtain ⟨v,u,y,h₀,h₁,h₂⟩ := ht
  refine ⟨v,u,y,?_,?_,?_⟩
  · rw [Diagram.base,← F.D.as_panel F.axis]
    funext b
    simpa [Diagram.term,F.fired_step,duo] using h₀ b
  · rw [Diagram.base,← F.D.as_panel F.axis,← F.D.as_panel F.axis]
    funext b
    rw [Pi.add_apply,Diagram.term,Diagram.term,← sum_add_distrib,Pi.zero_apply,← h₁ b]
    refine sum_congr rfl fun i _ => ?_
    simp only [F.fired_step,F.fired_shift,pow_zero,pow_one]
    ring
  · rw [Diagram.base,← F.D.as_panel F.axis,← F.D.as_panel F.axis,← F.D.as_panel F.axis]
    funext b
    simp only [Pi.add_apply,Pi.smul_apply,Diagram.term,Pi.zero_apply,smul_eq_mul,
      mul_sum,← sum_add_distrib]
    rw [← h₂ b]
    refine sum_congr rfl fun i _ => ?_
    simp only [F.fired_step,F.fired_shift,pow_zero,pow_one]
    ring

end Hepta.Mirror.Frame

