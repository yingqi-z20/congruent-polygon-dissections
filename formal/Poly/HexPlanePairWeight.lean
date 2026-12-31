module

public import Poly.HexPlanePairCycle
public import Poly.HexPlaneCopies

@[expose] public section

/-!
# Additive weights and selective line counts

Arbitrary rational-linear functions give the rationality test. Applying
the floor test to just the second axis isolates the directed area, modulo
the rationals whose denominators avoid p.
-/

noncomputable section
namespace Poly.HexPair
open HexStrip HexArrows

variable {p : ℕ}

structure Model (p : ℕ) where
  T : Paving (2*3) (Faces p 2)
  A : T.Axes
  C : Copies T
  x : Fin 2 → ℝ
  y : Fin 2 → ℝ
  hx : ∀ t : Faces p 2, |A.a t| = x t.2
  hy : ∀ t : Faces p 2, |A.b t| = y t.2

private theorem inc_linear (f : ℝ →ₗ[ℚ] ℝ) (x a : ℝ) : inc f x a = f |a| := by
  have h := inc_endpoints id x a
  rw [inc_id] at h
  rw [inc_endpoints,h]
  exact (map_sub f _ _).symm

private theorem third (i : Axis) : ∃ j k : Axis, j ≠ k ∧ ∀ u v : Axis, u ≠ v →
    (avoid i u v ↔ ((j = u ∧ k = v) ∨ (j = v ∧ k = u))) := by
  exact (show ∀ i : Axis, ∃ j k : Axis, j ≠ k ∧ ∀ u v : Axis, u ≠ v →
    (avoid i u v ↔ ((j = u ∧ k = v) ∨ (j = v ∧ k = u))) by decide) i

namespace Model
variable (M : Model p)

def layout : Layout p where
  u a l := M.A.U (a,l)
  v a l := M.A.V (a,l)
  dif a l := M.A.distinct (a,l)
  moves := M.C.permutes M.A

theorem weights (F : Axis → Axis → Prop) [∀ a b, Decidable (F a b)] (d : Fin 2 → ℝ) :
    M.layout.N F 0*d 0 + M.layout.N F 1*d 1 =
      ∑ t, if F (M.A.U t) (M.A.V t) then d t.2 else 0 := by
  unfold Layout.N
  rw [count_cast _,count_cast _,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.sum_univ_two,ite_mul,one_mul,zero_mul]
  rfl

theorem linear (f : ℝ →ₗ[ℚ] ℝ) (i : Axis) :
    M.layout.E 0 i * (f (M.x 0)*f (M.y 0)) +
    M.layout.E 1 i * (f (M.x 1)*f (M.y 1)) = f 1 * f 1 := by
  obtain ⟨j,k,hjk,e⟩ := third i
  rw [Layout.E,Layout.E,M.weights (avoid i) (fun l => f (M.x l)*f (M.y l))]
  have h := M.A.sum_rect le_rfl j k f f
  rw [ite_eq_right hjk,map_zero,sub_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h
  simp only [e _ _ (M.A.distinct t),Paving.Axes.rect,inc_linear,M.hx,M.hy]
  by_cases h₁ : j = M.A.U t ∧ k = M.A.V t
  · have h₂ : ¬(j = M.A.V t ∧ k = M.A.U t) := fun he =>
      M.A.distinct t (h₁.1.symm.trans he.1)
    rw [ite_eq_left (.inl h₁),ite_eq_left h₁,ite_eq_right h₂,add_zero]
  · simp only [h₁,false_or,↓reduceIte,zero_add,mul_comm]

def area (l : Fin 2) := M.x l * M.y l

theorem unit (i : Axis) :
    M.layout.E 0 i * M.area 0 + M.layout.E 1 i * M.area 1 = 1 := by
  simpa [area] using M.linear (LinearMap.id : ℝ →ₗ[ℚ] ℝ) i

variable (hp : p.Prime) (h : 3 < p)

include hp h in
theorem rational (l : Fin 2) :
    (∃ r : ℚ, (r:ℝ) = M.x l) ∧ (∃ r : ℚ, (r:ℝ) = M.y l) := by
  have he (f : ℝ →ₗ[ℚ] ℝ) (hf : f 1 ≠ 0) : f (M.x l) * f (M.y l) ≠ 0 := by
    have hw := M.layout.nonzero hp h (mul_ne_zero hf hf) (M.linear f)
    rcases (show ∀ l : Fin 2, l = 0 ∨ l = 1 by decide) l with rfl|rfl
    · exact hw.1
    · exact hw.2
  exact ⟨rational_of_linear fun f hf => left_ne_zero_of_mul (he f hf),
    rational_of_linear fun f hf => right_ne_zero_of_mul (he f hf)⟩

include hp h in
theorem good_side (l : Fin 2) : Good p (M.x l) ∨ Good p (M.y l) := by
  apply Good.factor hp (M.rational hp h l).1 (M.rational hp h l).2
  let L := M.layout.law hp h M.unit
  rcases (show ∀ l : Fin 2, l = 0 ∨ l = 1 by decide) l with rfl|rfl
  · exact L.scaled hp h
  · exact L.flip.scaled hp h

end Model
end Poly.HexPair
