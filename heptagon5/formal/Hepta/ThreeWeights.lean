module
public import Hepta.LargePencil

@[expose] public section
noncomputable section
namespace Hepta.Pencil
open Complex Jet
open scoped ComplexConjugate

open Module Function

/-- For three nonzero weights of total mass zero, if the two weighted
means and their mixed product vanish, one of the two triples is constant.
This identity also works over an arbitrary field. -/
theorem constant_factor {K : Type*} [Field K] (c x y : Fin 3 → K)
    (hc : ∀ i, c i ≠ 0) (h : ∑ i, c i = 0)
    (hx : ∑ i, c i*x i = 0) (hy : ∑ i, c i*y i = 0)
    (hz : ∑ i, c i*(x i*y i) = 0) :
    (∃ a, ∀ i, x i=a) ∨ (∃ b, ∀ i, y i=b) := by
  simp only [Fin.sum_univ_three] at h hx hy hz
  have e : c 0*(x 0-x 2)*(y 0-y 1)=0 := by
    linear_combination hz - x 2 * hy - y 1 * hx + x 2 * y 1 * h
  rcases mul_eq_zero.mp e with h₀|h₁
  · have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (hc _))
    have hw : c 1*(x 1-x 2)=0 := by linear_combination hx - x 2*h - c 0*h₂
    have h₃ := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (hc _))
    left
    exact ⟨x 2,fun i => by fin_cases i; exact h₂; exact h₃; rfl⟩
  have hw : c 2*(y 2-y 1)=0 := by linear_combination hy - y 1*h - c 0*h₁
  have h₃ := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (hc _))
  right
  exact ⟨y 1,fun i => by fin_cases i; exact sub_eq_zero.mp h₁; rfl; exact h₃⟩

end Hepta.Pencil

