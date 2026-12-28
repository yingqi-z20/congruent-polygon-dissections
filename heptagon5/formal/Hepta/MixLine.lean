module
public import Hepta.MixSeed

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap

/-- The two Boolean rows along the real lift of the angular group.
The increments of the two direct placements are a and -b. -/
structure Line (a b : ℝ) where
  P : ℝ → ℕ
  N : ℝ → ℕ
  J : ℝ → ℕ
  left : ∀ t, J t=P (t-a)+P (t+b)+N t
  right : ∀ t, J t=N (t+a)+N (t-b)+P t
  cap : ∀ t, J t≤1

namespace Line
variable {a b t : ℝ} (D : Line a b)

def rev : Line b a where
  P t := D.P (-t)
  N t := D.N (-t)
  J t := D.J (-t)
  left t := by
    rw [D.left,show -(t-b)= -t+b by ring,show -(t+a)= -t-a by ring,add_comm (D.P _)]
  right t := by
    rw [D.right,show -(t+b)= -t-b by ring,show -(t-a)= -t+a by ring,add_comm (D.N _)]
  cap t := D.cap _

theorem threeP (h : D.P t=1) : D.J t=1 ∧ D.J (t+a)=1 ∧ D.J (t-b)=1 := by
  have hu := D.cap t
  have hv := D.cap (t+a)
  have hw := D.cap (t-b)
  have h₀ := D.right t
  have h₁ := D.left (t+a)
  have h₂ := D.left (t-b)
  rw [add_sub_cancel_right] at h₁
  rw [sub_add_cancel] at h₂
  omega

theorem threeN (h : D.N t=1) : D.J t=1 ∧ D.J (t-a)=1 ∧ D.J (t+b)=1 := by
  have hu := D.cap t
  have hv := D.cap (t-a)
  have hw := D.cap (t+b)
  have h₀ := D.left t
  have h₁ := D.right (t-a)
  have h₂ := D.right (t+b)
  rw [sub_add_cancel] at h₁
  rw [add_sub_cancel_right] at h₂
  omega

theorem partner (h : D.N t=1) :
    D.P (t-2*a)=1 ∨ D.P (t+b-a)=1 ∨ D.P (t+2*b)=1 := by
  obtain ⟨_,hu,hv⟩ := D.threeN h
  rw [D.left,show t-a-a=t-2*a by ring,show t-a+b=t+b-a by ring] at hu
  rw [D.left,show t+b+b=t+2*b by ring] at hv
  have he := D.cap (t+b-a)
  rw [D.right,sub_add_cancel,show t+b-a-b=t-a by ring] at he
  omega

theorem nearby (ha : 0<a) (hb : 0<b) (he : D.J t=1) :
    ∃ u, t-2*a≤u ∧ u≤t+2*b ∧ D.P u=1 := by
  rw [D.left] at he
  rcases (show D.P (t-a)=1 ∨ D.P (t+b)=1 ∨ D.N t=1 by omega) with h|h|h
  · exact ⟨_,by linarith,by linarith,h⟩
  · exact ⟨_,by linarith,by linarith,h⟩
  rcases D.partner h with hu|hu|hu
  · exact ⟨_,le_rfl,by linarith,hu⟩
  · exact ⟨_,by linarith,by linarith,hu⟩
  exact ⟨_,by linarith,le_rfl,hu⟩

end Line
end Hepta.Mix

