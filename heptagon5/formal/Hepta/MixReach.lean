module
public import Hepta.MixLine

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap

namespace Line
variable {a b l r : ℝ} (D : Line a b)

def Lone := D.P 0=1 ∧ D.N (a-b)=0
def Void (l r : ℝ) := ∀ t, -l<t → t<r → t≠0 → D.P t≠1

theorem Lone.flip {D : Line a b} (h : D.Lone) : D.rev.Lone := by
  simpa [Lone,rev,neg_sub] using h

theorem Void.flip {D : Line a b} (h : D.Void l r) : D.rev.Void r l := fun t hl hr ht =>
  h (-t) (by linarith) (by linarith) (neg_ne_zero.mpr ht)

theorem after_a (h : D.Lone) : D.P a=1 ∨ D.N (2*a)=1 := by
  have hh := (D.threeP h.1).2.1
  rw [zero_add,D.right,← two_mul,h.2] at hh
  omega

theorem reach (ha : 0<a) (hb : 0<b) (h : D.Lone)
    (hl : 0<l) (hg : 3*(a+b)<l+r) (hv : D.Void l r) : r≤2*(a+b) := by
  by_contra! hr
  have h₀ (t : ℝ) (hp : 0<t) (ht : t≤2*(a+b)) : D.P t≠1 :=
    hv t (by linarith) (by linarith) hp.ne'
  have he := (D.after_a h).resolve_left (h₀ _ ha (by linarith))
  have hx := (D.threeN he).2.2
  have h₁ := h₀ (a+b) (by linarith) (by linarith)
  have h₂ := h₀ (2*(a+b)) (by linarith) le_rfl
  have h₃ := h₀ b hb (by linarith)
  have h₄ := h₀ (a+b+b) (by linarith) (by linarith)
  rw [D.left,show 2*a+b-a=a+b by ring,show 2*a+b+b=2*(a+b) by ring] at hx
  have hy : D.N (2*a+b)=1 := by omega
  have hz := (D.threeN hy).2.1
  rw [show 2*a+b-a=a+b by ring,D.left,add_sub_cancel_left] at hz
  have ht := D.cap b
  rw [D.right,add_comm b a,sub_self] at ht
  have hw := (D.threeP h.1).1
  rw [D.left,zero_sub,zero_add] at hw
  have hu : D.P (-a)=1 := by omega
  have hla : l≤a := le_of_not_gt fun hf => hv _ (neg_lt_neg hf)
    (by linarith) (neg_ne_zero.mpr ha.ne') hu
  have hp := D.partner hy
  rw [add_sub_cancel_left,show 2*a+b+b-a=a+b+b by ring] at hp
  exact hv _ (by linarith) (by linarith) (by linarith) ((hp.resolve_left h₃).resolve_left h₄)

end Line
end Hepta.Mix

