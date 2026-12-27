module
public import Hepta.Exceptional

@[expose] public section
noncomputable section
namespace Hepta.Num
open Finset Complex
open scoped ComplexConjugate

variable {K ι : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
  {f : ι → K} {s t : Finset ι} {m : ℕ}

omit [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem four_dvd {u : K} (hu : u ^ 2 = -1) (hm : u ^ m = 1) : 4 ∣ m := by
  have he : orderOf u = 2 ^ (1+1) := by
    apply orderOf_eq_prime_pow
    · rw [pow_one,hu]; norm_num
    · rw [pow_succ,pow_one,pow_mul,hu]; norm_num
  rw [show (4:ℕ) = 2^(1+1) from rfl,← he]
  exact orderOf_dvd_iff_pow_eq_one.mpr hm

/-- In the exceptional case the three seventh powers coincide and the
two on the other side have quotient of order four. -/
theorem pattern (hm : 0 < m) (h3 : ¬3 ∣ m) (hf : ∀ i, f i ^ m = 1)
    (hs : s.card = 3) (ht : t.card = 2)
    (h : sqSum s f - sqSum t f = 7) :
    (∀ i ∈ s, ∀ j ∈ s, f i = f j) ∧
    (∀ i ∈ t, ∀ j ∈ t, i ≠ j → (f i / f j)^2 = -1) ∧ 4 ∣ m := by
  classical
  have hh (i) : IsOfFinOrder (f i) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hf i⟩
  have he (σ : K →ₐ[ℚ] ℂ) : 7 ≤ ‖∑ i ∈ s, σ (f i)‖^2 := by
    have hu := congrArg σ h
    rw [map_sub,map_sqSum s hh,map_sqSum t hh,map_ofNat,← ofReal_sub,
      ← ofReal_ofNat] at hu
    linarith [ofReal_injective hu,sq_nonneg ‖∑ i ∈ t, σ (f i)‖]
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp ht
  simp only [sum_insert (show i ∉ ({j,k} : Finset ι) by simp [hij,hik]),
    sum_insert (show j ∉ ({k} : Finset ι) by simp [hjk]), sum_singleton,← add_assoc] at he
  have h₁ := equal_of_high hm h3 (hf i) (hf j) (hf k) he
  have h₂ := equal_of_high hm h3 (hf i) (hf k) (hf j) (by
    intro σ
    rw [add_right_comm]
    exact he σ)
  have hx := fin_ne (hh i)
  have hy := fin_ne (hh u)
  have hz := fin_ne (hh v)
  simp [sqSum,hij,hik,hjk,huv,← h₁,← h₂] at h
  have heq : f u ^ 2 = -(f v ^ 2) := by
    field_simp at h
    linear_combination -h
  have h₃ : (f u/f v)^2 = -1 := by rw [div_pow,heq,neg_div,div_self (pow_ne_zero _ hz)]
  have h₄ : (f v/f u)^2 = -1 := by rw [← inv_div,inv_pow,h₃,inv_neg,inv_one]
  have h₅ := four_dvd h₃ (m := m) (by rw [div_pow,hf,hf,div_one])
  simp [← h₁,← h₂,h₃,h₄,h₅]

omit [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem one (ht : t.card = 1) (hf : ∀ i, IsOfFinOrder (f i)) : sqSum t f = 1 := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp ht
  rw [sqSum,sum_singleton,sum_singleton,mul_inv_cancel₀ (fin_ne (hf i))]

theorem lift_or_four (hm : 0 < m) (h3 : ¬3 ∣ m) (hf : ∀ i, f i ^ m = 1)
    (hc : s.card + t.card = 5) (hs : s.Nonempty) (ht : t.Nonempty) (h : sqSum s f = sqSum t f) :
    sqSum s (raise f 7) = sqSum t (raise f 7) ∨ 4 ∣ m := by
  have hh (i) : IsOfFinOrder (f i) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hf i⟩
  have hp (i) : raise f 7 i ^ m = 1 := by rw [raise,pow_right_comm,hf,one_pow]
  have h₁ := card_pos.mpr hs
  have h₂ := card_pos.mpr ht
  rcases (by omega : s.card = 1 ∨ s.card = 2 ∨ t.card = 2 ∨ t.card = 1) with e|e|e|e
  · left
    rw [one e hh] at h
    rw [one e (fin_raise hh 7),four (by omega : t.card = 4) hh h.symm]
  · have he : t.card = 3 := by omega
    exact (three he e hh h.symm).imp Eq.symm (fun hx => (pattern hm h3 hp he e hx).2.2)
  · have he : s.card = 3 := by omega
    exact (three he e hh h).imp_right (fun hx => (pattern hm h3 hp he e hx).2.2)
  · left
    rw [one e hh] at h
    rw [one e (fin_raise hh 7),four (by omega : s.card = 4) hh h]

end Hepta.Num
