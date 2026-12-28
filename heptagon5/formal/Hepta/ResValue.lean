module
public import Hepta.NoThird

/-! A cyclotomic integer identity can be tested in a finite field. -/

@[expose] public section
noncomputable section
namespace Hepta
open Polynomial

theorem transfer_cyclo {K : Type*} [Field K] {m : ℕ}
    {z : ℂ} {w : K} (hz : IsPrimitiveRoot z m) (hw : IsPrimitiveRoot w m)
    (hm : 0 < m) {P : ℤ[X]} (h : aeval z P = 0) : aeval w P = 0 := by
  have hd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hm) h
  rw [← cyclotomic_eq_minpoly hz hm] at hd
  obtain ⟨Q,rfl⟩ := hd
  rw [map_mul,aeval_def,eval₂_eq_eval_map,map_cyclotomic]
  rw [IsRoot.def.mp (hw.isRoot_cyclotomic hm),zero_mul]

theorem lift_cyclo {K : Type*} [Field K] {m : ℕ} {z : ℂ} {w : K}
    (hz : IsPrimitiveRoot z m) (hw : IsPrimitiveRoot w m) (hm : 0 < m)
    {P Q : ℤ[X]} (h : aeval z P = aeval z Q) : aeval w P = aeval w Q := by
  rw [← sub_eq_zero,← map_sub] at h ⊢
  exact transfer_cyclo hz hw hm h

theorem pow_mod_eq {K : Type*} [Monoid K] {x : K} {n : ℕ} (h : x ^ n = 1) (j) :
    x ^ (j % n) = x ^ j := by
  nth_rw 2 [← Nat.mod_add_div j n]
  rw [pow_add,pow_mul,h,one_pow,mul_one]

end Hepta
