module
public import Hepta.SmallInteger

@[expose] public section
noncomputable section
namespace Hepta.Num
open Finset Complex
open scoped ComplexConjugate

variable {K ι : Type*} [Field K] [CharZero K]

/-- A seventh power in characteristic zero, together with its integral error. -/
theorem fresh (s : Finset ι) {f : ι → K} (hf : ∀ i, IsIntegral ℤ (f i)) :
    IsIntegral ℤ (((∑ i ∈ s, f i)^7 - ∑ i ∈ s, f i^7) / 7) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isIntegral_zero : IsIntegral ℤ (0:K))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    let x := f i
    let y := ∑ i ∈ s, f i
    have hx : IsIntegral ℤ x := hf i
    have hy : IsIntegral ℤ y := IsIntegral.sum _ (fun i _ => hf i)
    have h := (hx.mul hy).mul ((hx.add hy).mul (((hx.pow 2).add (hx.mul hy)).add (hy.pow 2) |>.pow 2))
    convert h.add ih using 1
    dsimp [x,y]
    ring

def sqSum (s : Finset ι) (f : ι → K) :=
  (∑ i ∈ s, f i) * ∑ i ∈ s, (f i)⁻¹

def raise (f : ι → K) (k : ℕ) := fun i => (f i)^k

variable {f : ι → K} {s t : Finset ι}

theorem square_integral (s : Finset ι) (hf : ∀ i, IsOfFinOrder (f i)) :
    IsIntegral ℤ ((sqSum s f ^ 7 - sqSum s (raise f 7)) / 7) := by
  let b := ∑ i ∈ s, (f i)⁻¹
  let c := ∑ i ∈ s, (f i)^7
  have h₁ := fresh s (fun i => integer (hf i))
  have h₂ := fresh s (fun i => integer (inv_fin (hf i)))
  have hb : IsIntegral ℤ b := IsIntegral.sum _ (fun i _ => integer (inv_fin (hf i)))
  have hc : IsIntegral ℤ c := IsIntegral.sum _ (fun i _ => (integer (hf i)).pow 7)
  simp only [sqSum,raise,inv_pow] at h₂ ⊢
  convert (h₁.mul (hb.pow 7)).add (hc.mul h₂) using 1
  dsimp [b,c]
  ring

variable [Algebra ℚ K]

omit [CharZero K] in
theorem map_sqSum (s : Finset ι) (hf : ∀ i, IsOfFinOrder (f i)) (σ : K →ₐ[ℚ] ℂ) :
    σ (sqSum s f) = ((‖∑ i ∈ s, σ (f i)‖^2 : ℝ):ℂ) := by
  have h : ∑ i ∈ s, σ (f i)⁻¹ = conj (∑ i ∈ s, σ (f i)) := by
    rw [map_sum]
    exact sum_congr rfl (fun i _ => unit_inv (hf i) σ)
  rw [sqSum,map_mul,map_sum,map_sum,h,mul_conj,normSq_eq_norm_sq]

omit [CharZero K] in
theorem sum_le (s : Finset ι) (hf : ∀ i, IsOfFinOrder (f i)) (σ : K →ₐ[ℚ] ℂ) :
    ‖∑ i ∈ s, σ (f i)‖ ≤ s.card := by
  apply (norm_sum_le _ _).trans
  simp [fun i => unit_norm (hf i) σ]

omit [CharZero K] [Algebra ℚ K] in
theorem fin_raise (hf : ∀ i, IsOfFinOrder (f i)) (k) (i) :
    IsOfFinOrder (raise f k i) := (hf i).pow

variable [FiniteDimensional ℚ K]

theorem four (hs : s.card = 4) (hf : ∀ i, IsOfFinOrder (f i)) (h : sqSum s f = 1) :
    sqSum s (raise f 7) = 1 := by
  have one_add (σ : K →ₐ[ℚ] ℂ) : ‖σ (∑ i ∈ s, f i)‖ = 1 := by
    have hu := map_sqSum s hf σ
    rw [h,map_one,← ofReal_one] at hu
    rw [map_sum]
    nlinarith [ofReal_injective hu,norm_nonneg (∑ i ∈ s, σ (f i))]
  have lift {g : ι → K} (hg : ∀ i, IsOfFinOrder (g i))
      (hu : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (∑ i ∈ s, g i)‖ = 1) :
      (∑ i ∈ s, g i)^7 = ∑ i ∈ s, (g i)^7 := by
    have hz : ((∑ i ∈ s, g i)^7 - ∑ i ∈ s, g i^7)/7 = 0 := by
      apply small (fresh s (fun i => integer (hg i)))
      intro σ
      rw [map_div₀,map_sub,map_pow,map_sum σ (fun i => g i^7),map_ofNat,norm_div,norm_ofNat]
      have he := sum_le s (fin_raise hg 7) σ
      rw [hs] at he
      apply (div_lt_one (by norm_num : (0:ℝ) < 7)).mpr
      refine (norm_sub_le ..).trans_lt ?_
      rw [norm_pow,hu,one_pow]
      change 1 + ‖∑ i ∈ s, σ (raise g 7 i)‖ < 7
      norm_num at he
      linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (by norm_num))
  have hs₁ := lift hf one_add
  have hs₂ := lift (g := fun i => (f i)⁻¹) (fun i => inv_fin (hf i)) (by
    intro σ
    rw [map_sum]
    simp_rw [fun i => unit_inv (hf i) σ]
    rw [← map_sum,Complex.norm_conj,← map_sum]
    exact one_add σ)
  simp only [sqSum,raise,inv_pow] at h hs₂ ⊢
  rw [← hs₁,← hs₂,← mul_pow,h,one_pow]

end Hepta.Num
