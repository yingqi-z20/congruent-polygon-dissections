module
public import Hepta.Cyclotomic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace Hepta.Num
open Finset Complex
open scoped ComplexConjugate

variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

/-- A nonzero algebraic integer has a conjugate of absolute value at least one. -/
theorem small {x : K} (hi : IsIntegral ℤ x)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ < 1) : x = 0 := by
  classical
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  have e := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← hz] at e
  change (algebraMap ℚ ℂ) (z:ℚ) = _ at e
  rw [map_intCast] at e
  have hlt : ‖(z:ℂ)‖ < 1 := by
    rw [e,norm_prod]
    let t := (univ : Finset (K →ₐ[ℚ] ℂ))
    have ht : t.Nonempty := ⟨IsAlgClosed.lift,mem_univ _⟩
    change ∏ σ ∈ t, ‖σ x‖ < 1
    obtain ⟨a,ha⟩ := ht
    rw [← mul_prod_erase t _ ha]
    have hle : ∏ σ ∈ t.erase a, ‖σ x‖ ≤ 1 :=
      prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => (h i).le)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hle) (h a)
  have hzero : z = 0 := by
    by_contra hn
    rw [Complex.norm_intCast] at hlt
    exact hlt.not_ge (by exact_mod_cast Int.one_le_abs hn)
  exact Algebra.norm_eq_zero_iff.mp (by rw [← hz,hzero,map_zero])

omit [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem integer {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)

omit [FiniteDimensional ℚ K] in
theorem unit_norm {x : K} (hx : IsOfFinOrder x) (σ : K →ₐ[ℚ] ℂ) : ‖σ x‖ = 1 :=
  by
    obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,h,map_one]) hn.ne'

omit [FiniteDimensional ℚ K] in
theorem unit_inv {x : K} (hx : IsOfFinOrder x) (σ : K →ₐ[ℚ] ℂ) :
    σ x⁻¹ = conj (σ x) := by rw [map_inv₀,inv_eq_conj (unit_norm hx σ)]


omit [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem inv_fin {x : K} (hx : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨k,hk,he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by rw [inv_pow,he,inv_one]⟩

omit [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem fin_ne {x : K} (hx : IsOfFinOrder x) : x ≠ 0 := by
  obtain ⟨k,hk,he⟩ := hx.exists_pow_eq_one
  rintro rfl
  exact zero_ne_one ((zero_pow hk.ne').symm.trans he)

end Hepta.Num
