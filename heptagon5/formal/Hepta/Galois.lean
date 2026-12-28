module
public import Hepta.ModeBound
public import Mathlib.NumberTheory.Cyclotomic.Gal

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset Polynomial
open IsCyclotomicExtension
variable {m n k : ℕ}

/-- Powers coprime to the modulus act simultaneously on all its roots. -/
theorem cyc_aut (hm : 0 < m) (hk : k.Coprime m) :
    ∃ σ : Cyc m ≃ₐ[ℚ] Cyc m, ∀ x : Cyc m, x^m = 1 → σ x = x^k := by
  let : NeZero m := ⟨hm.ne'⟩
  have := cyc_ext hm
  let u := ZMod.unitOfCoprime k hk
  let h := cyclotomic.irreducible_rat hm
  let τ := autEquivPow (Cyc m) h
  refine ⟨τ.symm u,fun x hx => ?_⟩
  rw [autEquivPow_apply_of_pow_eq_one (Cyc m) h _ hx]
  change x ^ ((τ (τ.symm u) : ZMod m).val) = _
  rw [MulEquiv.apply_symm_apply,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
  nth_rw 2 [← Nat.mod_add_div k m]
  rw [pow_add,pow_mul,hx,one_pow,mul_one]

namespace Num
variable {K F ι : Type*} [Field K] [Field F] {s t : Finset ι}

theorem sq_map (σ : K →+* F) (s : Finset ι) (a : ι → K) :
    σ (sqSum s a) = sqSum s (fun i => σ (a i)) := by
  simp only [sqSum,map_mul,map_sum,map_inv₀]

theorem sq_congr {a b : ι → K} (h : ∀ i ∈ s, a i = b i) :
    sqSum s a = sqSum s b := by
  rw [sqSum,sqSum,sum_congr rfl h,sum_congr (f := fun i => (a i)⁻¹) rfl
    (show ∀ i ∈ s, (a i)⁻¹ = (b i)⁻¹ from fun i hi => by rw [h i hi])]

theorem sq_scale {a : ι → K} {c : K} (hc : c ≠ 0) (s : Finset ι) :
    sqSum s (fun i => a i / c) = sqSum s a := by
  simp only [sqSum,div_eq_mul_inv,mul_inv_rev,inv_inv,← sum_mul,← mul_sum]
  rw [mul_assoc,← mul_assoc c⁻¹,inv_mul_cancel₀ hc,one_mul]

theorem lift_values {a : ι → ℂ} (hm : 0 < m) (ha : ∀ i, a i^m = 1) :
    ∃ f : ι → Cyc m, (∀ i, f i ^ m = 1) ∧ ∀ i, (f i:ℂ) = a i := by
  exact ⟨fun i => ⟨_,mem_cyc hm (ha i)⟩,fun i => Subtype.ext (by simpa using ha i),fun i => rfl⟩

theorem sq_equiv {a : ι → ℂ} {f : ι → Cyc m} (he : ∀ i, (f i:ℂ) = a i)
    (s : Finset ι) (k : ℕ) : (↑(sqSum s (raise f k)):ℂ) = sqSum s (raise a k) := by
  simp [sqSum,raise,he]

theorem sq_aut {a : ι → ℂ} (hm : 0 < m) (hk : k.Coprime m) (ha : ∀ i, a i ^ m = 1)
    (h : sqSum s a = sqSum t a) : sqSum s (raise a k) = sqSum t (raise a k) := by
  obtain ⟨f,hf,he⟩ := lift_values hm ha
  have hh : sqSum s f = sqSum t f := Subtype.ext (by simpa [sqSum,he] using h)
  obtain ⟨σ,hσ⟩ := cyc_aut hm hk
  have hp := congrArg σ hh
  simp only [sqSum,map_mul,map_sum,map_inv₀,hσ _ (hf _)] at hp
  rw [← sq_equiv he,← sq_equiv he]
  exact congrArg (fun x : Cyc m => (x:ℂ)) hp

end Num

namespace Diagram
open Num Gr
variable {g : Fin 5 → Placement} (D : Diagram g m)
theorem sing_wave (hm : 0 < m) (d : Rate) (k : ℕ) :
    det g (wave d k) = 0 ↔ D.Sing k := by
  obtain ⟨f,_,he⟩ := in_field hm D.normalized
  rw [stationary hm D.normalized he]
  have h (i) : (f i:ℂ) = D.values i := he i
  rw [Sing,← sq_equiv h,← sq_equiv h]
  exact ⟨fun hx => by rw [hx],Subtype.ext⟩

theorem sing_aut (hm : 0 < m) (hk : k.Coprime m) (h : D.Sing n) : D.Sing (n*k) := by
  have ha (i) : raise D.values n i ^ m = 1 := by rw [raise,pow_right_comm,D.val_pow,one_pow]
  simpa only [Sing,sqSum,raise,← pow_mul] using (sq_aut hm hk ha h)

end Diagram
end Hepta

