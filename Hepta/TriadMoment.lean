module
public import Hepta.TriadCount

@[expose] public section
noncomputable section
namespace Hepta.Triad
open Complex Jet
open scoped ComplexConjugate


open WeightMoment Finset
namespace Model
variable (M : Model)

theorem step (i j v b) : value (M.g i) j v b =
    xy (M.diagram.freq b i) ^ j * v (b ^^ (M.g i).rev) := by
  cases b
  · rw [value,Diagram.freq,ite_eq_right (by decide),M.xy_coeff]
    rfl
  · rw [value,Diagram.freq,ite_eq_left rfl,show xy (M.diagram.coeff i)⁻¹ = conj (xy (M.diagram.coeff i))
      by rw [xy_conj]; rfl,M.xy_coeff]
    rfl

theorem shift (i b) : swapConj b (M.g i).t = M.diagram.trans b i := by
  cases b
  · rw [trans]; rfl
  rw [Diagram.trans_pair,M.axis,M.trans,Circle.coe_one,mul_one]
  rfl


theorem firstMoment {j : ℕ} (h : Valid M.g j) :
    ∃ v w : Duo, (M.diagram.panel j 0 0).act v = duo 1 1 ∧
      (M.diagram.panel (j+1) 0 0).act w + (M.diagram.panel j 1 0).act v = 0 := by
  obtain ⟨v,w,h₀,h₁⟩ := h
  refine ⟨v,w,?_,?_⟩
  · rw [← M.diagram.as_panel M.axis]
    funext b
    simpa [Diagram.term,M.step,duo] using h₀ b
  · rw [← M.diagram.as_panel M.axis,← M.diagram.as_panel M.axis]
    funext b
    rw [Pi.add_apply,Diagram.term,Diagram.term,← sum_add_distrib,Pi.zero_apply,← h₁ b]
    refine sum_congr rfl fun i _ => ?_
    simp only [M.step,M.shift,pow_zero,pow_one]
    ring

variable {M} {L : Layout 7}

theorem Fits.fixed (h : M.Fits L) : M.T=0 := by
  obtain ⟨v,w,e,k⟩ := M.firstMoment (WeightMoment.edge h.realizes (j:=7) (by decide) (by decide))
  obtain ⟨hb,ht⟩ := h.centered
  rw [M.block,M.split (by decide)] at e
  rw [M.block,M.split (by decide),M.direct (by decide),hb,mul_zero,add_zero] at k
  have h0 := congrFun e false
  rw [Panel.act_false,duo_false] at h0
  linear_combination project k + v true * ht - M.T * h0

def C (M : Model) : ℂ := (M.x+M.y+M.z)/3

theorem Fits.real (h : M.Fits L) : conj M.C = M.C := by
  have e := L.sum_centroid
  simp_rw [← h _ _] at e
  simp [Fin.sum_univ_succ,g,Placement.atPt,h.fixed,Circle.coe_mul,Circle.coe_pow] at e
  have e' : L.centroid+conj L.centroid + M.x+M.y+M.z=0 := by
    linear_combination e - (M.a:ℂ)*L.centroid * M.cube
  have k := congrArg (starRingEnd ℂ) e'
  simp only [map_add,starRingEnd_self_apply,map_zero] at k
  simp only [C,map_div₀,map_add,map_ofNat]
  linear_combination (k-e')/3

end Model
end Hepta.Triad

