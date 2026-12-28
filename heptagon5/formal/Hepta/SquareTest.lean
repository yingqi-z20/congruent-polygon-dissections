module
public import Hepta.Triple

@[expose] public section
noncomputable section
namespace Hepta.Num

theorem coprime_one {G : Type*} [Monoid G] {x : G} {m k : ℕ} (h : m.Coprime k)
    (hm : x^m = 1) (hk : x^k = 1) : x = 1 := by
  apply orderOf_eq_one_iff.mp
  have he := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hm) (orderOf_dvd_iff_pow_eq_one.mpr hk)
  rw [h] at he
  exact Nat.eq_one_of_dvd_one he

variable {K : Type*} [Field K] [CharZero K] {a b c z : K} {m : ℕ}

theorem nonzero (hm : 0 < m) (h : z ^ m = 1) : z ≠ 0 := by
  rintro rfl
  rw [zero_pow hm.ne'] at h
  exact zero_ne_one h

theorem no_third (hm : 0 < m) (h3 : ¬3 ∣ m) (h : z^m = 1) :
    1 + tracePair z ≠ 0 := by
  have hz := nonzero hm h
  intro he
  unfold tracePair at he
  field_simp at he
  have hc : z ^ 3 = 1 := by linear_combination (z-1)*he
  have hu := coprime_one ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3) hc h
  rw [hu] at he
  norm_num at he

theorem no_sixth (ho : Odd m) (h : z^m = 1) : pair z ≠ 3 := by
  have hz := nonzero (show 0 < m by obtain ⟨t,ht⟩ := ho; omega) h
  intro he
  unfold pair tracePair at he
  field_simp at he
  have hc : z ^ 3 = -1 := by linear_combination (z+1)*he
  have hu := congrArg (fun x : K => x^m) hc
  simp only [pow_right_comm z 3 m,h,one_pow,ho.neg_one_pow] at hu
  norm_num at hu

theorem mix_step (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0)
    (h : triple a b c = pair z) (h₂ : triple (a^2) (b^2) (c^2) = pair (z^2)) :
    mixed a b c = 4 * triple a b c - 2 := by
  rw [square_triple ha hb hc,pair_square hz,← h] at h₂
  linear_combination - h₂/2

theorem three_steps (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0)
    (h : triple a b c = pair z) (h₂ : triple (a^2) (b^2) (c^2) = pair (z^2))
    (h₄ : triple (a^4) (b^4) (c^4) = pair (z^4)) :
    let x := triple a b c
    (x-3)*(x^2-3*x+1) = 0 := by
  have hd := mix_step ha hb hc hz h h₂
  have hd' := mix_step (pow_ne_zero 2 ha) (pow_ne_zero 2 hb) (pow_ne_zero 2 hc)
    (pow_ne_zero 2 hz) h₂ (by simpa only [← pow_mul] using h₄)
  rw [square_mixed ha hb hc,square_triple ha hb hc,hd] at hd'
  dsimp only
  linear_combination - hd'/2

/-- No restriction on divisibility by three for the odd case. -/
theorem odd_three_two (ho : Odd m) (hz : z ^ m = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : triple a b c = pair z) (h₂ : triple (a^2) (b^2) (c^2) = pair (z^2))
    (h₄ : triple (a^4) (b^4) (c^4) = pair (z^4)) :
    a^5 = b^5 ∧ a^5 = c^5 ∧ z^5 = 1 := by
  have hn := nonzero (show 0 < m by obtain ⟨t,ht⟩ := ho; omega) hz
  have hx := (mul_eq_zero.mp (three_steps ha hb hc hn h h₂ h₄)).resolve_left
    (sub_ne_zero.mpr (by rw [h]; exact no_sixth ho hz))
  have hd := mix_step ha hb hc hn h h₂
  have hx' : triple a c b = triple a b c := by simp only [triple,add_right_comm a c b,
    add_right_comm a⁻¹ c⁻¹ b⁻¹]
  have hd' : mixed a c b = mixed a b c := by
    rw [mixed,mixed,add_right_comm a c b,add_right_comm a⁻¹ c⁻¹ b⁻¹,mul_right_comm a c b]
  refine ⟨fifth_triple ha hb hc hd hx,fifth_triple ha hc hb (by rw [hx',hd',hd]) (by rw [hx']; exact hx),?_⟩
  apply ratio_five hn
  rw [h,pair] at hx
  linear_combination hx

theorem opposite_sign (hm : 0 < m) (h3 : ¬3 ∣ m)
    (ha : a^m = 1) (hb : b^m = 1) (hc : c^m = 1) (hz : z ≠ 0)
    (h : triple a b c = pair z) (h₂ : triple (a^2) (b^2) (c^2) = pair (-(z^2))) :
    False := by
  have ha' := nonzero hm ha
  have hb' := nonzero hm hb
  have hc' := nonzero hm hc
  rw [square_triple ha' hb' hc',pair_neg,pair_square hz,← h] at h₂
  have hu : triple a b c ^ 2 - mixed a b c = 0 := by linear_combination h₂/2
  rw [← triangle_product ha' hb' hc'] at hu
  exact (mul_ne_zero (mul_ne_zero (no_third hm h3 (by rw [div_pow,ha,hb,div_one]))
    (no_third hm h3 (by rw [div_pow,hb,hc,div_one])))
    (no_third hm h3 (by rw [div_pow,hc,ha,div_one]))) hu

end Hepta.Num

