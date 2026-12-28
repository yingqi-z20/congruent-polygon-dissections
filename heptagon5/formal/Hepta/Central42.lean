module
public import Hepta.OnlyCenter
public import Hepta.FourthResidual

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Jet
variable {g : Fin 5 → Placement} {m : ℕ} (D : Diagram g m)

theorem release {j} (hv : (D.relay j).vanishes) (x y : ℂ) :
    D.skip j 0 (x • (D.base (j+2)).R) (y • (D.base (j+4)).R) = 0 ∧
    D.skip (j+2) (x • (D.base (j+2)).R) (y • (D.base (j+4)).R) 0 = 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := hv
  have a : x * (D.relay j).aa + y * (D.relay j).ab = 0 := by rw [ha,hb]; ring
  have b : x * (D.relay j).ba + y * (D.relay j).bb = 0 := by rw [hc,hd]; ring
  simpa only [relay,← D.skip_smul,← D.skip_add,smul_zero,add_zero,zero_add] using And.intro a b

theorem Four.central {D : Diagram g m} {u w y a b : Signal}
    (h : D.Four u w y a b) {j}
    (h₁ : (D.base (j+1)).det ≠ 0) (h₂ : (D.base (j+2)).det ≠ 0)
    (h₃ : (D.base (j+3)).det ≠ 0) (h₄ : (D.base (j+4)).det = 0)
    (h₅ : (D.base (j+5)).det ≠ 0) (h₆ : (D.base (j+6)).det = 0)
    (h₇ : (D.base (j+7)).det ≠ 0) (h₈ : (D.base (j+8)).det ≠ 0)
    (h₉ : (D.base (j+9)).det ≠ 0)
    (hb : (D.base (j+4)).b ≠ 0) (hc : (D.base (j+6)).b ≠ 0)
    (hv : (D.relay (j+2)).vanishes) :
    D.fourth u (j+4) = 0 ∧ D.fourth u (j+6) = 0 := by
  have hl := h.last h₁ h₃ h₄ h₅ h₇
  have hr := h.last (j:=j+2) h₃ h₅ h₆ h₇ h₉
  have hx := h.second_free (j:=j+2) h₃ h₄ h₅ hb
  have hy := h.second_free (j:=j+4) h₅ h₆ h₇ hc
  rw [h.second_fixed h₁ h₂ h₃,hx,hy,(D.release hv _ _).1,add_zero] at hl
  rw [h.second_fixed (j:=j+6) h₇ h₈ h₉,hx,hy,(D.release hv _ _).2,add_zero] at hr
  exact ⟨hl,hr⟩

end Hepta.Diagram

namespace Hepta.Q42
open Jet Diagram

def lower (o : Bool) := if o then 37 else 16

theorem lower_eq (o) : lower o + 2 = startAt o 0 := by cases o <;> rfl

theorem neighborhood : ∀ o, let j := lower o
    mainFreq o (j+1) = false ∧ mainFreq o (j+2) = false ∧ mainFreq o (j+3) = false ∧
    mainFreq o (j+4) = true ∧ mainFreq o (j+5) = false ∧ mainFreq o (j+6) = true ∧
    mainFreq o (j+7) = false ∧ mainFreq o (j+8) = false ∧ mainFreq o (j+9) = false :=
  by decide +kernel

namespace Pose
variable {L : Layout 7} {z : ℂ} {w : Run} (h : Pose L z w)

theorem fourth_imposed (hw : w ∈ runs) (he : w.extra = false)
    (hn : ∀ i, i ≠ 0 → ¬(h.residual i).vanishes) (hv : (h.residual 0).vanishes) :
    h.diag.fourth h.isolated (pivot w.side) = 0 ∧
      h.diag.fourth h.isolated (pivot w.side + 2) = 0 := by
  obtain ⟨x,hx⟩ := h.pure hw he hn
  obtain ⟨v,y,a,b,hf⟩ := h.diag.fourier x.property h.axis
  rw [show (fun j => pick j x.val) = h.isolated from funext hx] at hf
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := neighborhood w.side
  have ha := h.singular hw h₄
  have hb := h.singular hw h₆
  rw [residual,← lower_eq] at hv
  rw [← center_eq,← lower_eq]
  exact hf.central (h.regular hw he h₁) (h.regular hw he h₂) (h.regular hw he h₃)
    ha (h.regular hw he h₅) hb (h.regular hw he h₇) (h.regular hw he h₈)
    (h.regular hw he h₉) (h.modes hw ha).2 (h.modes hw hb).2 hv

theorem quartic (hw : w ∈ runs) (he : w.extra = false) :
    (∃ i, i ≠ 0 ∧ (h.residual i).vanishes) ∨
      ((h.residual 0).vanishes ∧ (∀ i, i ≠ 0 → (h.residual i).det = 0) ∧
      h.diag.fourth h.isolated (pivot w.side) = 0 ∧
      h.diag.fourth h.isolated (pivot w.side + 2) = 0) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨hv,hs⟩ := (h.quadratic hw he).resolve_left hn
  push Not at hn
  exact ⟨hv,hs,h.fourth_imposed hw he hn hv⟩

end Pose
end Hepta.Q42

