module
public import Hepta.MixNormals

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem wrap_theta (u : Circle) (p δ : ℝ) :
    ∃ q : ℝ, -1≤q ∧ q≤1 ∧ (u:ℂ)=ray (p+δ-q) := by
  obtain ⟨v,hv,hu,he⟩ := tick_in (tick ((p+δ+1)/2)/u)
  refine ⟨2*v-1,by linarith,by linarith,?_⟩
  rw [show p+δ-(2*v-1)=2*((p+δ+1)/2-v) by ring,← ray_tick,tick_sub,he,div_div_cancel]

theorem angle_lower {x : ℝ} (he : (ray x).re≤(ρ^6).re) : 2/7≤|x| := by
  by_contra! h
  apply he.not_gt
  rw [show x=2*(x/2) by ring,← ray_tick]
  obtain ⟨ha,hb⟩ := abs_lt.mp h
  exact near_one (by linarith) (by linarith)

theorem ray_ratio (x y z t : ℝ) : ray x/ray y*ray z/ray t=ray (x-y+z-t) := by
  rw [ray_sub,ray_add,ray_sub]

theorem angle_fence {m : ℕ} (hm : m=1 ∨ m=2) {q d : ℝ} (hq : q≤1) (hd : d<2/7)
    (ha : ∀ i j : ℕ, i≤m → m<j → j≤3 →
      2/7 ≤ |q+(2*i-m)/7-2*j/7+d|) : q+d≤m/7 := by
  rcases hm with rfl|rfl
  · have h₁ := ha 0 2 (by decide) (by decide) (by decide)
    have h₂ := ha 1 2 (by decide) (by decide) (by decide)
    have h₃ := ha 0 3 (by decide) (by decide) (by decide)
    have h₄ := ha 1 3 (by decide) (by decide) (by decide)
    norm_num at h₁ h₂ h₃ h₄ ⊢
    rw [le_abs] at h₁ h₂ h₃ h₄
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
      rcases h₄ with h₄|h₄ <;> linarith
  have h₁ := ha 0 3 (by decide) (by decide) (by decide)
  have h₂ := ha 1 3 (by decide) (by decide) (by decide)
  have h₃ := ha 2 3 (by decide) (by decide) (by decide)
  norm_num at h₁ h₂ h₃ ⊢
  rw [le_abs] at h₁ h₂ h₃
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;> linarith

end Hepta.Mix

