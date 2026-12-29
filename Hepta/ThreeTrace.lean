module
public import Hepta.TraceRange

@[expose] public section
noncomputable section
namespace Hepta.Num
open Complex
open scoped ComplexConjugate

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {x y z : K}

omit [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem trace_quad (hx : IsOfFinOrder x) : x^2 - pulseTrace x * x + 1 = 0 := by
  rw [pulseTrace,add_mul,inv_mul_cancel₀ (fin_ne hx)]
  ring

omit [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem trace_six (hx : IsOfFinOrder x) (h : pulseTrace x = -2 ∨ pulseTrace x = -1 ∨
    pulseTrace x = 1 ∨ pulseTrace x = 2) : x^6 = 1 := by
  have hq := trace_quad hx
  rcases h with h|h|h|h <;> rw [h] at hq
  · have he : (x+1)^2 = 0 := by linear_combination hq
    rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp he)]
    norm_num
  · linear_combination (x-1)*(x^3+1)*hq
  · linear_combination (x+1)*(x^3-1)*hq
  · have he : (x-1)^2 = 0 := by linear_combination hq
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp he),one_pow]

omit [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem gram (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    pulseTrace x ^ 2 + pulseTrace y ^ 2 + pulseTrace (x/y) ^ 2 -
    pulseTrace x * pulseTrace y * pulseTrace (x/y) = 4 := by
  unfold pulseTrace
  field_simp [fin_ne hx,fin_ne hy]
  ring

theorem gram_six (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hz : IsOfFinOrder z)
    (he : pulseTrace x + pulseTrace y + pulseTrace z = 1)
    (hd : pulseTrace x ^ 2 + pulseTrace y ^ 2 + pulseTrace z ^ 2 -
      pulseTrace x * pulseTrace y * pulseTrace z = 4) : x^6 = 1 := by
  let a := pulseTrace x
  let b := pulseTrace y
  let c := pulseTrace z
  have h : (2+a)*(b*c) = 2*(a^2-a)-3 := by
    change a+b+c = 1 at he
    change a^2+b^2+c^2-a*b*c=4 at hd
    linear_combination (b+c+1-a)*he - hd
  have ht (σ : K →ₐ[ℚ] ℂ) : ∃ r : ℝ, σ a = (r:ℂ) ∧ -1 ≤ r ∧ r ≤ 2 := by
    let l := 2*(σ x).re
    let u := 2*(σ y).re
    let v := 2*(σ z).re
    have ha : σ a = (l:ℂ) := trace_real hx σ
    have hb : σ b = (u:ℂ) := trace_real hy σ
    have hc : σ c = (v:ℂ) := trace_real hz σ
    have hp : (2+l)*(u*v) = 2*(l^2-l)-3 := by
      apply ofReal_injective
      push_cast
      simpa only [map_mul,map_add,map_pow,map_sub,map_ofNat,ha,hb,hc] using congrArg σ h
    have hq : l+u+v = 1 := by
      change a+b+c=1 at he
      apply ofReal_injective
      push_cast
      simpa only [map_add,map_one,ha,hb,hc] using congrArg σ he
    have hi : (l+1)*((l-2)*(l-7)) = (2+l)*(u-v)^2 := by
      linear_combination -(2+l)*(u+v+1-l)*hq+4*hp
    obtain ⟨hl,hr⟩ := trace_le hx σ
    refine ⟨l,ha,?_,hr⟩
    by_contra! hn
    have hne : (l+1)*((l-2)*(l-7)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    rw [hi] at hne
    exact hne.not_ge (mul_nonneg (by change -2 ≤ l at hl; linarith) (sq_nonneg _))
  have hb := (trace_int hy).mul (trace_int hz)
  apply trace_six hx
  rcases narrow_trace (trace_int hx) ht with h₁|h₀|h₁|h₂|hu
  · exact .inr (.inl h₁)
  · change a = 0 at h₀
    rw [h₀] at h
    exfalso
    apply not_half (K:=K)
    refine ⟨1+1+b*c,(isIntegral_one.add isIntegral_one).add hb,?_⟩
    linear_combination h
  · exact .inr (.inr (.inl h₁))
  · exact .inr (.inr (.inr h₂))
  · change a^2-a = 1 at hu
    rw [hu] at h
    have heq : (2+a)*(b*c) = -1 := by linear_combination h
    have hbc : b*c = 0 := by
      apply small hb
      intro σ
      obtain ⟨r,hr,hl,_⟩ := ht σ
      have hn : -1 < r := by
        refine hl.lt_of_ne fun eq => ?_
        have h' := congrArg σ hu
        rw [map_sub,map_pow,map_one,hr,← eq] at h'
        norm_num at h'
      have hh := congrArg σ heq
      rw [map_mul,map_add,map_ofNat,hr,map_neg,map_one] at hh
      have hx' : ‖(2:ℂ)+(r:ℂ)‖ = 2+r := by
        rw [← ofReal_ofNat,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      have h' := congrArg norm hh
      rw [norm_mul,hx',norm_neg,norm_one] at h'
      nlinarith
    rw [hbc,mul_zero] at heq
    norm_num at heq

end Hepta.Num
