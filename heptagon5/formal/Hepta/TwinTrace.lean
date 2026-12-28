module
public import Hepta.ThreeTrace

@[expose] public section
noncomputable section
namespace Hepta.Num
open Complex
open scoped ComplexConjugate
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {x y : K}

omit [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem quad_trace (hx : IsOfFinOrder x) (c : K) (h : x^2-c*x+1=0) :
    pulseTrace x = c := by
  apply mul_right_cancel₀ (fin_ne hx)
  linear_combination h - trace_quad hx

omit [CharZero K] in
theorem pos_trace (hx : IsOfFinOrder x) (hp : ∀ σ : K →ₐ[ℚ] ℂ, 0 < (σ x).re) :
    pulseTrace x = 2 ∨ pulseTrace x = 1 := by
  rcases positive_trace hx hp with e|e
  · rw [e,pulseTrace,inv_one]
    exact .inl (by ring)
  · exact .inr (quad_trace hx _ (by simpa using e))

omit [CharZero K] in
theorem neg_trace (hx : IsOfFinOrder x) (hp : ∀ σ : K →ₐ[ℚ] ℂ, (σ x).re < 0) :
    pulseTrace x = -2 ∨ pulseTrace x = -1 := by
  have hn : IsOfFinOrder (-x) := by
    rw [← neg_one_mul]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩).mul hx
  have h := pos_trace hn fun σ => by simpa using hp σ
  rw [pulseTrace,inv_neg,← neg_add] at h
  exact h.imp neg_eq_iff_eq_neg.mp neg_eq_iff_eq_neg.mp

omit [CharZero K] in
theorem twin_four_left (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : (2+x+y)*(2+x⁻¹+y⁻¹) = 1) : x^6 = 1 := by
  apply trace_six hx
  suffices pulseTrace x = -2 ∨ pulseTrace x = -1 from
    this.imp_right fun e => Or.inl e
  apply neg_trace hx
  intro σ
  have he := congrArg σ h
  rw [map_mul,map_add,map_add,map_add,map_add,map_ofNat,unit_inv hx,unit_inv hy,map_one] at he
  have hn : ‖(2:ℂ)+σ x+σ y‖ = 1 := by
    have hh := congrArg norm he
    rw [norm_mul,show 2+conj (σ x)+conj (σ y) = conj (2+σ x+σ y) by rw [map_add,map_add,map_ofNat],
      norm_conj,norm_one] at hh
    nlinarith [norm_nonneg (2+σ x+σ y)]
  have hh : ‖(2:ℂ)+σ x‖ ≤ 2 := by
    have ht := norm_sub_le ((2:ℂ)+σ x+σ y) (σ y)
    rw [add_sub_cancel_right,hn,unit_norm hy σ] at ht
    exact ht.trans (by norm_num)
  have hsq := Complex.sq_norm ((2:ℂ)+σ x)
  have hsq' := Complex.sq_norm (σ x)
  norm_num [normSq_apply,unit_norm hx σ] at hsq hsq'
  nlinarith [norm_nonneg ((2:ℂ)+σ x)]

omit [CharZero K] in
theorem twin_four (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : (2+x+y)*(2+x⁻¹+y⁻¹) = 1) : x^6=1 ∧ y^6=1 :=
  ⟨twin_four_left hx hy h,twin_four_left hy hx (by linear_combination h)⟩

omit [CharZero K] in
theorem twin_three (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : (2+x)*(2+x⁻¹) = (1+y)*(1+y⁻¹)) : x^6=1 ∧ y^6=1 := by
  have he : 5 + 2*pulseTrace x = 2 + pulseTrace y := by
    unfold pulseTrace
    linear_combination h - mul_inv_cancel₀ (fin_ne hx) + mul_inv_cancel₀ (fin_ne hy)
  have hn : pulseTrace x = -2 ∨ pulseTrace x = -1 := by
    apply neg_trace hx
    intro σ
    have ht := congrArg σ he
    rw [map_add,map_add,map_mul,map_ofNat,map_ofNat,trace_real hx,trace_real hy] at ht
    have hu := congrArg Complex.re ht
    norm_num at hu
    linarith [(trace_le hy σ).2]
  constructor
  · exact trace_six hx (hn.imp_right Or.inl)
  apply trace_six hy
  rcases hn with h|h <;> rw [h] at he
  · exact .inr (.inl (by linear_combination -he))
  exact .inr (.inr (.inl (by linear_combination -he)))

omit [CharZero K] in
theorem twin_peak (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : (2+x)*(2+x⁻¹) - (1+y)*(1+y⁻¹) = 7) :
    (x^6=1 ∧ y^6=1) ∨ (x^4=1 ∧ y^4=1) := by
  have he : 5 + 2*pulseTrace x - (2 + pulseTrace y) = 7 := by
    unfold pulseTrace
    linear_combination h - mul_inv_cancel₀ (fin_ne hx) + mul_inv_cancel₀ (fin_ne hy)
  have hn : pulseTrace x = 2 ∨ pulseTrace x = 1 := by
    apply pos_trace hx
    intro σ
    have ht := congrArg σ he
    rw [map_sub,map_add,map_add,map_mul,map_ofNat,map_ofNat,map_ofNat,
      trace_real hx,trace_real hy] at ht
    have hu := congrArg Complex.re ht
    norm_num at hu
    linarith [(trace_le hy σ).1]
  rcases hn with ha|ha <;> rw [ha] at he
  · have hh : (x-1)^2 = 0 := by
      have hv := trace_quad hx
      rw [ha] at hv
      linear_combination hv
    have hb : pulseTrace y = 0 := by linear_combination -he
    have hv := trace_quad hy
    rw [hb] at hv
    exact .inr ⟨by rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hh),one_pow],
      by linear_combination (y^2-1)*hv⟩
  · exact .inl ⟨trace_six hx (.inr (.inr (.inl ha))),trace_six hy (.inl
      (by linear_combination -he))⟩

theorem twin_two (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : (1+x+y)*(1+x⁻¹+y⁻¹) = 4 ∨ (1+x+y)*(1+x⁻¹+y⁻¹) - 4 = 7) :
    x^6=1 ∧ y^6=1 := by
  have t : IsOfFinOrder (x/y) := by rw [div_eq_mul_inv]; exact hx.mul (inv_fin hy)
  have he : (1+x+y)*(1+x⁻¹+y⁻¹) = 3 + (pulseTrace x + pulseTrace y + pulseTrace (x/y)) := by
    rw [pulseTrace,pulseTrace,pulseTrace,inv_div,div_eq_mul_inv,div_eq_mul_inv]
    linear_combination mul_inv_cancel₀ (fin_ne hx) + mul_inv_cancel₀ (fin_ne hy)
  have hp : pulseTrace x + pulseTrace y + pulseTrace (x/y) = 1 := by
    rcases h with h|h
    · linear_combination h - he
    let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    rw [he] at h
    have ht := congrArg σ h
    simp only [map_add,map_sub,map_ofNat,trace_real hx,trace_real hy,trace_real t] at ht
    have hu := congrArg Complex.re ht
    norm_num at hu
    have htv := (trace_le t σ).2
    rw [map_div₀] at htv
    linarith [(trace_le hx σ).2,(trace_le hy σ).2]
  exact ⟨gram_six hx hy t hp (gram hx hy),gram_six hy hx t (by linear_combination hp)
    (by linear_combination gram hx hy)⟩

end Hepta.Num
