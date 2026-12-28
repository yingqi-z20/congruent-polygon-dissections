module
public import Hepta.EdgePacket

@[expose] public section
noncomputable section
namespace Hepta.Jet.Panel
open scoped ComplexConjugate

theorem transversal (M : Panel) (hb : M.b ≠ 0) (hd : M.det = 0)
    {v : Duo} (hv : M.act v false ≠ 0) :
    ∃ x y : ℂ, y ≠ 0 ∧ v = x • M.R + y • duo 1 0 := by
  have ha : M.a ≠ 0 := by
    intro he
    simp [det,he,hb] at hd
  let x := -v true / M.a
  let y := v false - x*M.b
  have he : v = x • M.R + y • duo 1 0 := by
    funext b
    cases b
    · simp [R,y]
    simp [R,x,div_mul_cancel₀ _ ha]
  refine ⟨x,y,?_,he⟩
  intro h
  apply hv
  rw [he,h,zero_smul,add_zero,map_smul,Pi.smul_apply,act_false,R,duo_false,duo_true]
  ring
end Hepta.Jet.Panel

namespace Hepta.Q42.Pose
open Jet

variable {L : Layout 7} {z : ℂ} {w : Run} (h : Pose L z w)

theorem forward_zero (h₆ : (h.diag.base 36).det ≠ 0)
    (h₇ : (h.diag.base 37).det = 0) : h.diag.skip 35 (origin35 L) 0 0 = 0 := by
  have e := congrArg (h.diag.base 37).left h.forward37
  rw [map_add,Panel.cancel _ h₇,zero_add,map_zero,
    Panel.recover _ h₆ h.forward36] at e
  simpa only [Diagram.skip,Diagram.hop,map_zero,add_zero,zero_add,neg_zero,smul_zero] using e

theorem diagonal_zero (h₃ : (h.diag.base 33).det ≠ 0)
    (h₄ : (h.diag.base 34).det ≠ 0) (h₅ : (h.diag.base 35).det = 0)
    (h₆ : (h.diag.base 36).det ≠ 0) : h.diag.skip 33 0 (origin35 L) 0 = 0 := by
  have e := congrArg (h.diag.base 35).left (h.cross35 h₃)
  rw [← h.central35,map_add,Panel.cancel _ h₅,zero_add,map_smul,Panel.cancel _ h₅,smul_zero,
    Panel.recover _ h₆ h.forward36,Panel.recover _ h₄ (h.backward34 h₃)] at e
  simpa only [Diagram.skip,Diagram.hop,map_zero,add_zero,zero_add,smul_zero] using e

/-- At 35 the mother polygon supplies a vector transverse to the kernel.
Both the mixed and the pure second-order residual vanish on that vector. -/
theorem transverse (hw : w ∈ runs) (he : w.extra = false) (ho : w.side = true) :
    ∃ x y : ℂ, y ≠ 0 ∧
      x * (h.diag.relay 33).ba + y * h.diag.skip 35 (duo 1 0) 0 0 = 0 ∧
      x * (h.diag.relay 33).aa + y * h.diag.skip 33 0 (duo 1 0) 0 = 0 := by
  have h₃ := h.regular hw he (j:=33) (by rw [ho]; decide)
  have h₄ := h.regular hw he (j:=34) (by rw [ho]; decide)
  have h₅ := h.singular hw (j:=35) (by rw [ho]; decide)
  have h₆ := h.regular hw he (j:=36) (by rw [ho]; decide)
  have h₇ := h.singular hw (j:=37) (by rw [ho]; decide)
  have hv : (h.diag.base 35).act (origin35 L) false ≠ 0 := by rw [h.central35]; exact mass_ne
  obtain ⟨x,y,hy,hv'⟩ := Panel.transversal _ (h.modes hw h₅).2 h₅ hv
  have hf := h.forward_zero h₆ h₇
  have hg := h.diagonal_zero h₃ h₄ h₅ h₆
  rw [hv'] at hf hg
  refine ⟨x,y,hy,?_⟩
  simp only [Diagram.relay,← Diagram.skip_smul,← Diagram.skip_add,smul_zero,add_zero]
  exact ⟨hf,hg⟩

theorem raw_edge (hw : w ∈ runs) (he : w.extra = false) (ho : w.side = true)
    (hz : (h.diag.relay 33).ba = 0) : h.diag.skip 35 (duo 1 0) 0 0 = 0 := by
  obtain ⟨x,y,hy,hf,_⟩ := h.transverse hw he ho
  rw [hz,mul_zero,zero_add] at hf
  exact (mul_eq_zero.mp hf).resolve_left hy

theorem mixed_det (hw : w ∈ runs) (he : w.extra = false) (ho : w.side = true) :
    (h.diag.relay 33).ba * h.diag.skip 33 0 (duo 1 0) 0 -
    (h.diag.relay 33).aa * h.diag.skip 35 (duo 1 0) 0 0 = 0 := by
  obtain ⟨x,y,hy,hf,hg⟩ := h.transverse hw he ho
  apply (mul_eq_zero.mp (show y * _ = 0 from ?_)).resolve_left hy
  linear_combination (h.diag.relay 33).ba * hg - (h.diag.relay 33).aa * hf

end Hepta.Q42.Pose

