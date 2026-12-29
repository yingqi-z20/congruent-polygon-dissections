module
public import Hepta.BeamBlock

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

def twist (x : ℂ) (v : Duo) := duo (x*v false) (v true)

def point (k : ℕ) : ℂ := (F.u 0:ℂ)^k

theorem point_ne (k) : F.point k ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
theorem point_unit (k) : F.point k * conj (F.point k) = 1 := by
  rw [← inv_eq_conj (by rw [point,norm_pow,Circle.norm_coe,one_pow])]
  exact mul_inv_cancel₀ (F.point_ne _)

theorem shift_slice (hd : F.h ∣ k) (j p q b) :
    F.slice (j+k) p q b = F.point k * F.slice j p q b := by
  rw [slice,slice,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [pow_add,point,← Circle.coe_pow (F.u 0) k,F.flat.mp hd i,Circle.coe_pow]
    ring
  simp

theorem axis : F.D.axis=1 := one_mul _

theorem beam_term (hd : F.h ∣ k) (j p q v) :
    F.D.term (j+k) p q v = F.beam j p q 1 (conj (F.point k)) (twist (F.point k) v) := by
  rw [F.D.as_panel F.axis,F.plain,F.shift_slice hd,F.shift_slice hd]
  funext b
  have he : conj (gate p q) = gate p q := by simp [gate]
  cases b
  · rw [Panel.act_false]
    simp only [beam_apply,twist,duo_false,duo_true,map_mul,Bool.not_false]
    linear_combination -gate p q * v false * F.point_unit k
  rw [Panel.act_true]
  simp only [beam_apply,twist,duo_false,duo_true,map_mul,map_add,starRingEnd_self_apply,he,
    Bool.not_true]
  linear_combination -gate p q * v false * F.point_unit k

theorem point_unique (hj : F.h ∣ j) (hk : F.h ∣ k) (he : F.point j = F.point k)
    (hj' : j<F.m) (hk' : k<F.m) : j=k := by
  have h (i) : (F.u i^1)^j = (F.u i^1)^k := by
    rw [pow_one,← F.flat.mp hj i,← F.flat.mp hk i]
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_pow]
    exact he
  have hh := F.same_index h
  rw [atOrder,pow_one,← (root_primitive F.mpos).eq_orderOf] at hh
  exact (Nat.mod_eq_of_lt hj').symm.trans ((show j%F.m=k%F.m from hh).trans (Nat.mod_eq_of_lt hk'))

end Hepta.Mirror.Frame

