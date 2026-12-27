module
public import Hepta.SeventhPower

@[expose] public section
noncomputable section
namespace Hepta.Num
open Finset Complex
open scoped ComplexConjugate

variable {K ι : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
  {f : ι → K} {s t : Finset ι}

/-- The exact exceptional value in the three-against-two determinant. -/
theorem three (hs : s.card = 3) (ht : t.card = 2) (hf : ∀ i, IsOfFinOrder (f i))
    (h : sqSum s f = sqSum t f) :
    sqSum s (raise f 7) = sqSum t (raise f 7) ∨
    sqSum s (raise f 7) - sqSum t (raise f 7) = 7 := by
  let x := (sqSum s (raise f 7) - sqSum t (raise f 7)) / 7
  have hi : IsIntegral ℤ x := by
    have hu := square_integral s hf
    rw [h] at hu
    convert (square_integral t hf).sub hu using 1
    dsimp [x]
    ring
  have hz : x * (x-1) = 0 := by
    apply small (hi.mul (hi.sub isIntegral_one))
    intro σ
    let a := ‖∑ i ∈ s, σ (raise f 7 i)‖
    let b := ‖∑ i ∈ t, σ (raise f 7 i)‖
    have ha : a ≤ 3 := by simpa [hs] using sum_le s (fin_raise hf 7) σ
    have hb : b ≤ 2 := by simpa [ht] using sum_le t (fin_raise hf 7) σ
    have ha' : 0 ≤ a := norm_nonneg _
    have hb' : 0 ≤ b := norm_nonneg _
    let y : ℝ := (a^2-b^2)/7
    have hy : σ x = (y:ℂ) := by
      simp only [x,map_div₀,map_sub,map_ofNat,map_sqSum _ (fin_raise hf 7),y,a,b]
      push_cast
      rfl
    have hl : -4/7 ≤ y := by dsimp [y]; nlinarith [sq_nonneg a]
    have hr : y ≤ 9/7 := by dsimp [y]; nlinarith [sq_nonneg b]
    rw [map_mul,map_sub,map_one,hy,← ofReal_one,← ofReal_sub,← ofReal_mul,norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by nlinarith [sq_nonneg (2*y-1)],by nlinarith⟩
  rcases mul_eq_zero.mp hz with hz|hz
  · left
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (by norm_num))
  · right
    exact (div_eq_one_iff_eq (by norm_num : (7:K) ≠ 0)).mp (sub_eq_zero.mp hz)

omit [CharZero K] in
theorem positive_trace {x : K} (hx : IsOfFinOrder x)
    (hp : ∀ σ : K →ₐ[ℚ] ℂ, 0 < (σ x).re) :
    x = 1 ∨ x^2 - x + 1 = 0 := by
  by_cases hu : x = 1
  · exact .inl hu
  right
  have hz : x + x⁻¹ - 1 = 0 := by
    apply small (((integer hx).add (integer (inv_fin hx))).sub isIntegral_one)
    intro σ
    have hne : σ x ≠ 1 := fun h => hu (σ.injective (h.trans (map_one σ).symm))
    have hnorm := unit_norm hx σ
    have hlt : (σ x).re < 1 := by
      have h' : (σ x).re ≤ 1 := (re_le_norm _).trans_eq hnorm
      refine h'.lt_of_ne ?_
      intro h
      have hs := Complex.sq_norm (σ x)
      rw [normSq_apply,hnorm,h] at hs
      have hi : (σ x).im = 0 := by nlinarith
      exact hne (Complex.ext h hi)
    rw [map_sub,map_add,map_one,unit_inv hx,add_conj,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith [hp σ],by linarith⟩
  have h := congrArg (fun z => z*x) hz
  rw [sub_mul,add_mul,inv_mul_cancel₀ (fin_ne hx)] at h
  linear_combination h

private theorem two_near {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hl : 7 ≤ ‖a+b+c‖^2) : 0 < (a/b).re := by
  rw [div_eq_mul_inv,inv_eq_conj hb,mul_re,conj_re,conj_im]
  have hu : ‖a+b+c‖ ≤ ‖a+b‖ + 1 := (norm_add_le ..).trans_eq (by rw [hc])
  have h : 2 < ‖a+b‖^2 := by nlinarith [norm_nonneg (a+b+c),sq_nonneg (‖a+b‖-3/2)]
  rw [Complex.sq_norm,normSq_apply,add_re,add_im] at h
  have h₁ := Complex.sq_norm a
  have h₂ := Complex.sq_norm b
  rw [ha,normSq_apply] at h₁
  rw [hb,normSq_apply] at h₂
  nlinarith

variable {m : ℕ}

theorem equal_of_high (hm : 0 < m) (h3 : ¬3 ∣ m) {x y z : K}
    (hx : x^m = 1) (hy : y^m = 1) (hz : z^m = 1)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, 7 ≤ ‖σ x + σ y + σ z‖^2) : x = y := by
  have hf : IsOfFinOrder (x/y) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [div_pow,hx,hy,div_one]⟩
  have hp (σ : K →ₐ[ℚ] ℂ) : 0 < (σ (x/y)).re := by
    have hu (v : K) (hv : v^m = 1) := unit_norm
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hv⟩) σ
    rw [map_div₀]
    exact two_near (hu _ hx) (hu _ hy) (hu _ hz) (h σ)
  rcases positive_trace hf hp with he|he
  · exact (div_eq_one_iff_eq (fin_ne (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hy⟩))).mp he
  let u := x/y
  have e : u^3 = -1 := by dsimp [u]; linear_combination (x/y+1)*he
  have e₁ : (u^2)^3 = 1 := by rw [pow_right_comm,e]; norm_num
  have e₂ : (u^2)^m = 1 := by dsimp [u]; rw [pow_right_comm,div_pow,hx,hy]; simp
  have e₃ : orderOf (u^2) = 1 := by
    have ho := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr e₁) (orderOf_dvd_iff_pow_eq_one.mpr e₂)
    rw [(Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3] at ho
    exact Nat.eq_one_of_dvd_one ho
  have e₄ : u^2 = 1 := orderOf_eq_one_iff.mp e₃
  have e₅ : u = -1 := by simpa [pow_succ u 2,e₄] using e
  change u^2 - u + 1 = 0 at he
  rw [e₄,e₅] at he
  norm_num at he

end Hepta.Num
