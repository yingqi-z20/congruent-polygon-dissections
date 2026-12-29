module
public import Hepta.SideSlopes

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {F} {s : ℕ} {A C z : ℂ} {v : State}

theorem Common.forward (h : F.Common C A) (j b) :
    F.slice j 1 0 b = C*F.component j b + A*F.component (j+1) b := by
  simp only [slice,component,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [h i,pow_succ];ring
  simp

theorem Common.back (h : F.Common C A) (hj : 1 ≤ j) (b) :
    F.slice j 0 1 b = conj C*F.component j b + conj A*F.component (j-1) b := by
  simp only [slice,component,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [h i,map_add,map_mul,← inv_eq_conj (Circle.norm_coe _)]
    have he : (F.u i:ℂ)^j * (F.u i:ℂ)⁻¹=(F.u i:ℂ)^(j-1) := by
      rw [← div_eq_mul_inv,div_eq_iff (Circle.coe_ne_zero _),← pow_succ,Nat.sub_add_cancel hj]
    linear_combination conj A*he
  simp

theorem Common.mixed (h : F.Common C A) (hj : 1 ≤ j) (b) :
    F.slice j 1 1 b = (C*conj C+A*conj A)*F.component j b +
      C*conj A*F.component (j-1) b + conj C*A*F.component (j+1) b := by
  simp only [slice,component,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split
  · have he : (F.u i:ℂ)^j = (F.u i:ℂ)^(j-1) * F.u i := by rw [← pow_succ,Nat.sub_add_cancel hj]
    rw [h i,map_add,map_mul,pow_succ _ j,he]
    have ht : (F.u i:ℂ)*conj (F.u i:ℂ) = 1 := by
      rw [← inv_eq_conj (Circle.norm_coe _),mul_inv_cancel₀ (Circle.coe_ne_zero _)]
    linear_combination (F.u i:ℂ)^(j-1)*(C+F.u i*A)*conj A*ht
  simp

theorem Common.d_fwd (h : F.Common C A) (j) :
    F.delta j 1 0 = C*F.delta j 0 0 + A*F.delta (j+1) 0 0 := by
  simp only [delta,h.forward,F.slice_zero];ring

theorem Common.d_back (h : F.Common C A) (hj : 1 ≤ j) :
    F.delta j 0 1 = conj C*F.delta j 0 0 + conj A*F.delta (j-1) 0 0 := by
  simp only [delta,h.back hj,F.slice_zero];ring

theorem Common.d_mixed (h : F.Common C A) (hj : 1 ≤ j) :
    F.delta j 1 1 = (C*conj C+A*conj A)*F.delta j 0 0 +
      C*conj A*F.delta (j-1) 0 0 + conj C*A*F.delta (j+1) 0 0 := by
  simp only [delta,h.mixed hj,F.slice_zero];ring

end Hepta.Mirror.Frame

