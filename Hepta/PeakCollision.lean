module
public import Hepta.RotationPowers
public import Hepta.OrderChoice

@[expose] public section
noncomputable section
namespace Hepta.Num
open Complex Finset Module
open scoped ComplexConjugate


theorem small_product {a b c : ℝ} (hc : 0≤c) (h : a^2+b^2+c^2 ≤ 2) :
    a*b*c < 1 := by
  have h₁ : (2*a*b)*c ≤ (2-c^2)*c :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a-b)]) hc
  rcases hc.eq_or_lt with e|e
  · rw [← e,mul_zero];norm_num
  nlinarith [mul_nonneg (sq_nonneg (c-1)) (show 0≤c+2 by linarith)]

theorem product_dist {a b c : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (h : 7 ≤ ‖a+b+c‖^2) : ‖a-b‖*‖b-c‖*‖c-a‖ < 1 := by
  have he : ‖a-b‖^2+‖b-c‖^2+‖c-a‖^2+‖a+b+c‖^2 = 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
    simp only [← normSq_eq_norm_sq,normSq_apply,add_re,add_im,sub_re,sub_im]
    ring
  rw [ha,hb,hc] at he
  exact small_product (norm_nonneg _) (by linarith)

variable {K ι : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {s t : Finset ι} {f : ι → K}

omit [CharZero K] in
/-- The three algebraic-integer differences cannot all be nonzero.
This uses all embeddings only through the strict bound on their product. -/
theorem peak_collision (hf : ∀ i, IsOfFinOrder (f i)) (hs : s.card = 3)
    (h : sqSum s f - sqSum t f = 7) :
    ∃ i ∈ s, ∃ j ∈ s, i≠j ∧ f i=f j := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  have hd : (f i-f j)*(f j-f k)*(f k-f i)=0 := by
    have a := integer (hf i)
    have b := integer (hf j)
    have c := integer (hf k)
    apply small (((a.sub b).mul (b.sub c)).mul (c.sub a))
    intro σ
    rw [map_mul,map_mul,map_sub,map_sub,map_sub,norm_mul,norm_mul]
    apply product_dist (unit_norm (hf i) σ) (unit_norm (hf j) σ) (unit_norm (hf k) σ)
    have e := congrArg σ h
    rw [map_sub,map_sqSum _ hf,map_sqSum _ hf,map_ofNat,← ofReal_sub,← ofReal_ofNat] at e
    simp only [sum_insert (show i ∉ ({j,k}:Finset ι) from by simp [hij,hik]),
      sum_insert (show j ∉ ({k}:Finset ι) from by simp [hjk]),sum_singleton,← add_assoc] at e
    linarith [ofReal_injective e,sq_nonneg ‖∑ l ∈ t, σ (f l)‖]
  simp only [mul_eq_zero,sub_eq_zero] at hd
  rcases hd with (h|h)|h
  · exact ⟨i,by simp,j,by simp,hij,h⟩
  · exact ⟨j,by simp,k,by simp,hjk,h⟩
  exact ⟨k,by simp,i,by simp,hik.symm,h⟩

/-- Raising a singular character to the seventh power preserves singularity
unless both sets of relative directions collapse at order 42 or at order 28. -/
theorem peak_or (hf : ∀ i, IsOfFinOrder (f i)) (hc : s.card + t.card = 5)
    (hs : s.card = 3 ∨ s.card = 4) (h : sqSum s f = sqSum t f) :
    sqSum s (raise f 7) = sqSum t (raise f 7) ∨
    (SamePower s f 42 ∧ SamePower t f 42) ∨ (SamePower s f 28 ∧ SamePower t f 28) := by
  classical
  rcases hs with hs|hs
  · have ht : t.card = 2 := by omega
    rcases three hs ht hf h with e|e
    · exact .inl e
    obtain ⟨i,hi,j,hj,hij,hij'⟩ := peak_collision (fin_raise hf 7) hs e
    exact .inr (twin_power hf hc (card_pos.mp (by omega)) hi hj hij hij' h)
  have ht : t.card = 1 := by omega
  left
  rw [one ht (fin_raise hf 7)]
  exact four hs hf (h.trans (one ht hf))

end Hepta.Num

