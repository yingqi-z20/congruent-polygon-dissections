module
public import Hepta.AreaSecond
public import Hepta.Pairs42

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Jet
variable {m : ℕ} {g : Fin 5 → Placement} (D : Diagram g m)

/-- Eliminate the unknown moments of the prototype using the invertible
angular blocks before the first singular block. -/
def initial (j : ℕ) : Duo := (D.base j).inv (duo 1 1)

def next (j : ℕ) : Duo := -(D.base (j+1)).inv ((D.panel j 1 0).act (D.initial j))

def linear (j : ℕ) : ℂ := (D.base (j+1)).left ((D.panel j 1 0).act (D.initial j))

def launch (j : ℕ) : ℂ := (D.base (j+2)).left
  ((D.panel (j+1) 1 0).act (D.next j) + (2:ℂ)⁻¹ • (D.panel j 2 0).act (D.initial j))

structure Fired (j : ℕ) (v w y : Duo) : Prop where
  start : (D.base j).act v = duo 1 1
  one : (D.base (j+1)).act w + (D.panel j 1 0).act v = 0
  two : (D.base (j+2)).act y + (D.panel (j+1) 1 0).act w +
    (2:ℂ)⁻¹ • (D.panel j 2 0).act v = 0

namespace Fired
variable {D} {j v w y} (h : D.Fired j v w y)
include h

theorem origin (hd : (D.base j).det ≠ 0) : D.initial j = v := by
  rw [initial,← h.start,Panel.inv_act _ hd]

theorem first (hd : (D.base j).det ≠ 0) (hs : (D.base (j+1)).det = 0) : D.linear j = 0 := by
  have he := congrArg (D.base (j+1)).left h.one
  rw [map_add,Panel.cancel _ hs,zero_add,map_zero] at he
  rwa [linear,h.origin hd]

theorem second (hd : (D.base j).det ≠ 0) (he : (D.base (j+1)).det ≠ 0)
    (hs : (D.base (j+2)).det = 0) : D.launch j = 0 := by
  have hw : D.next j = w := by
    rw [next,h.origin hd]
    exact (Panel.recover _ he h.one).symm
  have ht := h.two
  rw [add_assoc] at ht
  have hc := congrArg (D.base (j+2)).left ht
  rw [map_add,Panel.cancel _ hs,zero_add,map_zero] at hc
  rwa [launch,hw,h.origin hd]

end Fired
end Hepta.Diagram

namespace Hepta.Q42.Pose
open Jet Finset WeightMoment
open scoped ComplexConjugate
variable {L : Layout 7} {z : ℂ} {w : Run} (h : Pose L z w)

theorem step (i j v b) : value (h.placements i) j v b =
    xy (h.diag.freq b i) ^ j * v (b ^^ (h.placements i).rev) := by
  cases b
  · rw [value,Diagram.freq,ite_eq_right (by decide),h.xy_coeff]
    rfl
  · rw [value,Diagram.freq,ite_eq_left rfl,show xy (h.diag.coeff i)⁻¹ = conj (xy (h.diag.coeff i))
      by rw [xy_conj]; rfl,h.xy_coeff]
    rfl

theorem shift (i b) : swapConj b (h.placements i).t = h.diag.trans b i := by
  cases b
  · rw [trans]; rfl
  rw [Diagram.trans_pair,h.axis,h.trans,Circle.coe_one,mul_one]
  rfl

theorem fire {j} (hj : j = 0 ∨ 7 ∣ j ∧ Odd j) : ∃ v u y, h.diag.Fired j v u y := by
  have ht : Second h.placements j := by
    rcases hj with rfl|⟨hd,ho⟩
    · exact area_second h.at_point
    · exact edge_second h.realizes hd ho
  obtain ⟨v,u,y,h₀,h₁,h₂⟩ := ht
  refine ⟨v,u,y,?_,?_,?_⟩
  · rw [Diagram.base,← h.diag.as_panel h.axis]
    funext b
    simpa [Diagram.term,h.step,duo] using h₀ b
  · rw [Diagram.base,← h.diag.as_panel h.axis,← h.diag.as_panel h.axis]
    funext b
    rw [Pi.add_apply,Diagram.term,Diagram.term,← sum_add_distrib,Pi.zero_apply,← h₁ b]
    refine sum_congr rfl fun i _ => ?_
    simp only [h.step,h.shift,pow_zero,pow_one]
    ring
  · rw [Diagram.base,← h.diag.as_panel h.axis,← h.diag.as_panel h.axis,← h.diag.as_panel h.axis]
    funext b
    simp only [Pi.add_apply,Pi.smul_apply,Diagram.term,Pi.zero_apply,smul_eq_mul,
      mul_sum,← sum_add_distrib]
    rw [← h₂ b]
    refine sum_congr rfl fun i _ => ?_
    simp only [h.step,h.shift,pow_zero,pow_one]
    ring

theorem first_shot (hw : w ∈ runs) {j} (hj : j = 0 ∨ 7 ∣ j ∧ Odd j)
    (hn : w.active j = false) (hs : mainFreq w.side (j+1) = true) :
    h.diag.linear j = 0 := by
  obtain ⟨v,u,y,hf⟩ := h.fire hj
  exact hf.first (fun e => Bool.false_ne_true (hn.symm.trans (h.modes hw e).1)) (h.singular hw hs)

def launchAt (o : Bool) : ℕ := if o then 21 else 0

theorem second_shot (hw : w ∈ runs) (he : w.extra = false) :
    h.diag.launch (launchAt w.side) = 0 := by
  have ht : ∀ o, let j := launchAt o
      mainFreq o j = false ∧ mainFreq o (j+1) = false ∧ mainFreq o (j+2) = true := by decide
  have hj : ∀ o, let j := launchAt o
      j = 0 ∨ 7 ∣ j ∧ Odd j := by
    rintro (_|_)
    · exact Or.inl rfl
    exact Or.inr ⟨by decide,10,rfl⟩
  obtain ⟨v,u,y,hf⟩ := h.fire (hj w.side)
  obtain ⟨ha,hb,hc⟩ := ht w.side
  exact hf.second (h.regular hw he ha) (h.regular hw he hb) (h.singular hw hc)

end Hepta.Q42.Pose

