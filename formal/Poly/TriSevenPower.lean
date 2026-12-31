module

public import Poly.TriSevenOrbit

@[expose] public section

/-! Higher angular moments on the common rotation group. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Set Complex

variable {m : ℕ} {P V : Set ℂ} {v z t : ℂ}

def power (hm : 0 < m) (P : Set ℂ) (z t : ℂ) (j : ℕ) : ℂ :=
  ∑ g ∈ group hm, (mark P (g*z) (g*t) : ℂ)*g^j

theorem power_cloud (hm : 0 < m) (P : Set ℂ) (z t : ℂ) (j : ℕ) :
    power hm P z t j = ∑ g ∈ cloud hm P z t, g^j := by
  rw [power,cloud,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  split
  next h => rw [h,Int.cast_one,one_mul]
  next h =>
    have hn : mark P (g*z) (g*t) = 0 := by
      have := mark_nonneg P (g*z) (g*t)
      have := mark_le P (g*z) (g*t)
      omega
    rw [hn,Int.cast_zero,zero_mul]

theorem power_zero (hm : 0 < m) (P : Set ℂ) (z t : ℂ) :
    power hm P z t 0 = (cloud hm P z t).card := by
  simp [power_cloud]

theorem power_rot (hm : 0 < m) (hv : v^m = 1) (P : Set ℂ) (z t : ℂ) (j : ℕ) :
    power hm (rot v P) z t j = v^j * power hm P z t j := by
  have hu := unit_of hm hv
  rw [power,power,Finset.mul_sum]
  symm
  apply Finset.sum_bijective (Equiv.mulLeft₀ v (not_zero hu)) (Equiv.mulLeft₀ v _).bijective
  · intro g
    simp [mul_pow,hv]
  intro g _
  simp only [Equiv.mulLeft₀_apply,mul_assoc,mark_rot hu,mul_pow]
  ring

theorem power_base (hm : 0 < m) (hv : v^m = 1) (P : Set ℂ) (z t : ℂ) (j : ℕ) :
    v^j * power hm P (v*z) (v*t) j = power hm P z t j := by
  have hu := unit_of hm hv
  rw [power,power,Finset.mul_sum]
  apply Finset.sum_bijective (Equiv.mulLeft₀ v (not_zero hu)) (Equiv.mulLeft₀ v _).bijective
  · intro g
    simp [mul_pow,hv]
  intro g _
  simp only [Equiv.mulLeft₀_apply,mul_assoc,mul_pow,mul_left_comm g v]
  ring

theorem power_add {ι : Type*} [Fintype ι] {A : ι → Set ℂ}
    (hm : 0 < m) (ht : Tiling V A) (hp : ∀ i, Region (A i)) (z : ℂ) (hd : t ≠ 0) (j : ℕ) :
    power hm V z t j = ∑ i, power hm (A i) z t j := by
  unfold power
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro g hg
  rw [← Finset.sum_mul,← Int.cast_sum,mark_sum ht hp (g*z)
    (mul_ne_zero (not_zero (unit_of hm ((mem_group hm).mp hg))) hd)]

theorem Center.power_zero (h : Center P V) (hm : 0 < m) (hw : ω^m = 1) (z : ℂ) (hd : t ≠ 0)
    {j : ℕ} (hj : ¬ 3 ∣ j) : power hm V z t j = 0 := by
  have he := power_base hm hw V z t j
  have hh : power hm V (ω*z) (ω*t) j = power hm V z t j := by
    apply Finset.sum_congr rfl
    intro g hg
    rw [mul_left_comm g ω,mul_left_comm g ω,
      h.invariant omega_third _ (mul_ne_zero (not_zero (unit_of hm ((mem_group hm).mp hg))) hd)]
  rw [hh] at he
  have hn : ω^j ≠ 1 := fun hh => hj ((root_primitive (by decide : 0 < 3)).dvd_of_pow_eq_one j hh)
  exact (mul_eq_zero.mp (show (ω^j-1)*power hm V z t j = 0 by rw [sub_mul,one_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr hn)

theorem Center.dvd_cloud (h : Center P V) (hm : 0 < m) (hw : ω^m = 1) (z : ℂ) (hd : t ≠ 0) :
    3 ∣ (cloud hm V z t).card := by
  let S := cloud hm V z t
  have hn : ∏ g ∈ S, g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g hg =>
    not_zero (unit_of hm ((mem_cloud hm).mp hg).1)
  have he : (∏ g ∈ S, ω*g) = ∏ g ∈ S, g := by
    apply Finset.prod_bijective (Equiv.mulLeft₀ ω omega_third.ne) (Equiv.mulLeft₀ ω _).bijective
    · intro g
      simp only [S,mem_cloud,Equiv.mulLeft₀_apply,mul_pow,hw,one_mul,mul_assoc]
      refine and_congr_right fun hg => ?_
      rw [h.invariant omega_third _ (mul_ne_zero (not_zero (unit_of hm hg)) hd)]
    · intro g _
      rfl
  rw [Finset.prod_mul_distrib,Finset.prod_const] at he
  apply (root_primitive (by decide : 0 < 3)).dvd_of_pow_eq_one
  exact mul_right_cancel₀ hn (he.trans (one_mul _).symm)

end Poly.TriSeven
