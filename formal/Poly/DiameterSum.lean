module

public import Poly.Basic
public import Hepta.Balance

@[expose] public section

/-! Angular finiteness of the endpoint jump data, with directions
parametrized by a unit complex scalar times any fixed nonzero vector. -/

noncomputable section
namespace Poly
open Hepta Set Complex Function

theorem tip_finite_angle {P : Set ℂ} (hp : Region P) {d : ℂ} (hd : d ≠ 0) :
    HasFiniteSupport (fun y : Circle => fun z : ℂ => tip P z ((y : ℂ) * d)) := by
  have hf := (hp.finite_angles hd).comp_of_injective (g := Inv.inv) inv_injective
  apply hf.subset
  intro y hy he
  apply hy
  funext z
  have ht := (hp.turned y⁻¹).coeff hd (z / y)
  change tips (turn y⁻¹ P) d = 0 at he
  rw [he, tip_turn, Circle.coe_inv, div_inv_eq_mul, div_inv_eq_mul,
    div_mul_cancel₀ _ (Circle.coe_ne_zero _), mul_comm d] at ht
  exact ht.symm

theorem tip_finite_angle_at {P : Set ℂ} (hp : Region P) {d : ℂ} (hd : d ≠ 0) (z : ℂ) :
    HasFiniteSupport (fun y : Circle => tip P z ((y : ℂ) * d)) :=
  (tip_finite_angle hp hd).comp (g := fun f : ℂ → ℤ => f z) rfl

end Poly
