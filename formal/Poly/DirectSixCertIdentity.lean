module

public import Poly.DirectSixCertColumn

@[expose] public section

/-! Turn the coefficient checks into polynomial identities. For each
u,v the chosen combination is xᵤ^4 yᵥ, so it cannot vanish if both
coordinates are nonzero. -/
namespace Poly.DirectSix.Series.Certificate
open Finset

variable (a : Mask) (W : Words) (h : Fin 16) (x y : Vec)

def slice (r : Fin 20) (l : Fin 4) : K :=
  ∑ i : Fin 4, (∑ j : Fin 8, weight W h r j * coeff a j i l) * (cubic x r * x i)

theorem collect (l : Fin 4) :
    (∑ k : Fin 35, (∑ r : Fin 20, ∑ i : Fin 4, if advance r i = k then
      ∑ j : Fin 8, weight W h r j * coeff a j i l else 0) * quartic x k) =
    ∑ r : Fin 20, slice a W h x r l := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm,slice]
  apply sum_congr rfl
  intro i _
  simp [ite_mul,advance_eval]

theorem expansion (r : Fin 20) :
    (∑ l, slice a W h x r l * y l) =
      ∑ j, weight W h r j * cubic x r * pair a x y j := by
  simp only [slice,pair,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := univ (α := Fin 8))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem isolate (hw : Good a W) (u v : Fin 4) (l : Fin 4) :
    (∑ r : Fin 20, slice a W (slot u v) x r l) =
      if v = l then x u ^ 4 else 0 := by
  rw [← collect]
  simp only [certified a W _ _ hw u v]
  by_cases he : v = l
  · simp [he,ite_mul,pure_eval]
  · simp [he]

theorem identity (hw : Good a W) (u v : Fin 4) :
    (∑ r : Fin 20, ∑ j, weight W (slot u v) r j * cubic x r * pair a x y j) =
      x u ^ 4 * y v := by
  simp only [← expansion]
  rw [sum_comm]
  simp only [← sum_mul,isolate a W x hw u v]
  simp [ite_mul]

theorem vanish (hw : Good a W) (hp : ∀ j, pair a x y j = 0) :
    (∀ i, x i = 0) ∨ (∀ i, y i = 0) := by
  by_cases hx : ∀ i, x i = 0
  · exact Or.inl hx
  obtain ⟨u,hu⟩ := not_forall.mp hx
  refine Or.inr (fun v => ?_)
  have he := identity a W x y hw u v
  simp only [hp,mul_zero,sum_const_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hu)

end Poly.DirectSix.Series.Certificate
