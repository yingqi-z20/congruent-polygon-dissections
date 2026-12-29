module
public import Hepta.FirstMoment
public import Hepta.Panel

@[expose] public section
noncomputable section
namespace Hepta.WeightMoment
open Complex
open scoped ComplexConjugate

open Set Function Finset Gr Rot

theorem rhs_off {j : ℕ} (h : ¬7 ∣ j) (n : ℕ) :
    (∑ᶠ y : Circle, wave j y * rhs n y) = 0 := by
  let s := ∑ᶠ y : Circle, wave j y * rhs n y
  have he : s = ((root 7)^j)⁻¹ * s := by
    unfold s
    rw [mul_finsum,← finsum_comp_equiv (Equiv.mulLeft r)]
    refine congrArg finsum (funext fun y => ?_)
    simp only [Equiv.coe_mulLeft,rhs_period,wave,Circle.coe_mul,mul_inv_rev,mul_pow,
      show (r:ℂ) = root 7 from rfl,inv_pow]
    ring
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,← he,sub_self] :
    (1-((root 7)^j)⁻¹)*s = 0)).resolve_left
    (sub_ne_zero.mpr fun e => h (((root_primitive (by decide : 0 < 7)).pow_eq_one_iff_dvd j).mp
      (inv_eq_one.mp e.symm)))

theorem rhs_even {j : ℕ} (h : 7 ∣ j) (ho : Even j) :
    (∑ᶠ y : Circle, wave j y * rhs 2 y) = (root 7 ^ 2 - 1)*14 := by
  have he (y : Circle) : wave j y * chi y = chi y := by
    by_cases hy : y^7 = 1
    · have ha : (y:ℂ)^j = 1 := by
        obtain ⟨l,rfl⟩ := h
        rw [← Circle.coe_pow,pow_mul,hy,one_pow,Circle.coe_one]
      simp [wave,inv_pow,ha]
    · simp [chi_ite,hy]
  have ht (y : Circle) : wave j y * rhs 2 y =
      (root 7 ^ 2 - 1) * (chi y + chi (-y)) := by
    have hx := he (-y)
    have hn : wave j (-y) = wave j y := by simp [wave,ho.neg_pow]
    rw [hn] at hx
    unfold rhs
    rw [neg_sq,one_pow,one_mul,mul_left_comm,mul_add,he,hx]
  simp_rw [ht]
  rw [← mul_finsum,finsum_add_distrib chi_count.1 chi_neg_count.1,chi_count.2,chi_neg_count.2]
  norm_num

end Hepta.WeightMoment

