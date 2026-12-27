module
public import Hepta.SmallInteger

@[expose] public section
noncomputable section
namespace Hepta.Num
open Finset Complex
open scoped ComplexConjugate

/-- In a relation 2 + x + y + z = 0 between roots of unity the
opposite of the repeated term occurs. No enumeration of orders is needed. -/
theorem opposite {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {x y z : K} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hz : IsOfFinOrder z)
    (h : x + y + z + 2 = 0) : x = -1 ∨ y = -1 ∨ z = -1 := by
  have e : x⁻¹ + y⁻¹ + z⁻¹ + 2 = 0 := by
    let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    apply (show Function.Injective σ from σ.injective)
    have he := congrArg (fun t => conj (σ t)) h
    simp only [map_add,map_zero,map_ofNat] at he
    rw [map_add,map_add,map_add,unit_inv hx,unit_inv hy,unit_inv hz,map_ofNat,map_zero]
    exact he
  have hp : y*z+x*z+x*y+2*x*y*z = 0 := by
    field_simp [fin_ne hx,fin_ne hy,fin_ne hz] at e
    linear_combination e
  have hs : x^2+y^2+z^2 = 4 * (1+x*y*z) := by
    linear_combination (x+y+z-2)*h - 2*hp
  have hq : 1+x*y*z = 0 := by
    apply small ((isIntegral_one).add (integer ((hx.mul hy).mul hz)))
    intro σ
    have he := congrArg σ hs
    rw [map_mul,map_ofNat,map_add,map_add,map_pow,map_pow,map_pow] at he
    have hl := congrArg norm he
    rw [norm_mul,norm_ofNat] at hl
    have hn : ‖σ x ^ 2 + σ y ^ 2 + σ z ^ 2‖ ≤ 3 := by
      refine (norm_add_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
      rw [norm_pow,norm_pow,norm_pow,unit_norm hx,unit_norm hy,unit_norm hz]
      norm_num
    linarith
  have he : (x+1)*((y+1)*(z+1)) = 0 := by
    linear_combination h + hp - hq
  simpa only [mul_eq_zero,add_eq_zero_iff_eq_neg] using he

theorem opposite_complex {x y z : ℂ} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (hz : IsOfFinOrder z) (h : x + y + z + 2 = 0) : x = -1 ∨ y = -1 ∨ z = -1 := by
  let m := orderOf x * orderOf y * orderOf z
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hx.orderOf_pos hy.orderOf_pos) hz.orderOf_pos
  have := cyc_ext hm
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ (Cyc m)
  let a : Cyc m := ⟨x,mem_cyc hm (orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))⟩
  let b : Cyc m := ⟨y,mem_cyc hm (orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))⟩
  let c : Cyc m := ⟨z,mem_cyc hm (orderOf_dvd_iff_pow_eq_one.mp (by dsimp [m]; simp))⟩
  have hf (v : Cyc m) (hv : IsOfFinOrder (v:ℂ)) : IsOfFinOrder v := by
    obtain ⟨k,hk,he⟩ := hv.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,Subtype.ext (by simpa using he)⟩
  have he : a + b + c + 2 = 0 := Subtype.ext (by norm_num [a,b,c]; exact h)
  rcases opposite (hf a hx) (hf b hy) (hf c hz) he with e|e|e
  · exact .inl (congrArg Subtype.val e)
  · exact .inr (.inl (congrArg Subtype.val e))
  · exact .inr (.inr (congrArg Subtype.val e))

end Hepta.Num
