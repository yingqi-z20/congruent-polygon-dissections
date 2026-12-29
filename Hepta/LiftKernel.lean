module
public import Hepta.Exponential

@[expose] public section
noncomputable section
namespace Hepta.Jet
open PowerSeries Function Matrix Module
open scoped nonZeroDivisors

variable {I J : Type} [Fintype J]

/-- A subspace can be detected on as many coordinates as its dimension. -/
theorem observers (S : Submodule ℂ (J → ℂ)) :
    ∃ d : ℕ, d = finrank ℂ S ∧ ∃ f : Fin d → J,
      ∀ x ∈ S, (∀ i, x (f i) = 0) → x = 0 := by
  classical
  let b := finBasis ℂ S
  let W := Matrix.of fun i j => (b i).val j
  have hi : LinearIndependent ℂ W.row :=
    b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have he : W.rank = finrank ℂ S := by
    rw [← W.finrank_span_range_row,finrank_span_eq_card hi,Fintype.card_fin]
  obtain ⟨f,hf⟩ := Height.select_columns W
  refine ⟨W.rank,he,f,?_⟩
  intro x hx ht
  let r := b.repr ⟨x,hx⟩
  let c : Fin (finrank ℂ S) → ℂ := fun i => r i
  have hr : c ᵥ* W = x := by
    ext1 j
    have e := congrArg (fun a : S => a.val j) (b.sum_repr ⟨x,hx⟩)
    simpa only [c,r,vecMul,dotProduct,W,of_apply,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul] using e
  let V := (W.submatrix id f)ᵀ
  have hv : V *ᵥ c = 0 := by
    rw [show V = _ from rfl,mulVec_transpose]
    exact funext fun i => (congrFun hr (f i)).trans (ht i)
  have hn := rank_nullity V
  rw [show V.rank = W.rank from (rank_transpose _).trans hf,Fintype.card_fin] at hn
  have hz : nullity V = 0 := by omega
  have he' : LinearMap.ker V.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hz
  have h₀ : c = 0 := (LinearMap.ker_eq_bot.mp he')
    (show V.mulVecLin c = V.mulVecLin 0 by rw [map_zero]; exact hv)
  rw [← hr,h₀,zero_vecMul]

/-- The constant terms of formal solutions. The lifting equations have
arbitrarily high order even when only two coefficients are inspected. -/
def liftSpace (A : Matrix I J Ser) : Submodule ℂ (J → ℂ) where
  carrier := {f | ∃ v : J → Ser, A *ᵥ v = 0 ∧ ∀ j, constantCoeff (v j) = f j}
  zero_mem' := ⟨0,mulVec_zero _,fun j => map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    exact ⟨u+v,by rw [mulVec_add,hu,hv,zero_add],fun j => by simp [he,hf]⟩
  smul_mem' := by
    rintro c _ ⟨u,hu,he⟩
    exact ⟨C c • u,by rw [mulVec_smul,hu,smul_zero],fun j => by simp [he]⟩

variable (A : Matrix I J Ser) {d : ℕ} (f : Fin d → J)

theorem strip (hf : ∀ x ∈ liftSpace A, (∀ i, x (f i) = 0) → x = 0) (n : ℕ)
    (v : J → Ser) (hv : A *ᵥ v = 0) (ho : ∀ i, v (f i) = 0) :
    ∀ j, coeff n (v j) = 0 := by
  have hc (j) : constantCoeff (v j) = 0 := by
    exact congrFun (hf _ ⟨v,hv,fun _ => rfl⟩ (fun i => by simp [ho])) j
  induction n generalizing v with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    choose w hw using fun j => X_dvd_iff.mpr (hc j)
    have hl : v = (PowerSeries.X : Ser) • w := funext hw
    have h₁ : A *ᵥ w = 0 := by
      rw [hl,mulVec_smul] at hv
      exact (smul_eq_zero.mp hv).resolve_left PowerSeries.X_ne_zero
    have h₂ (i) : w (f i) = 0 :=
      (mul_eq_zero.mp ((hw _).symm.trans (ho i))).resolve_left PowerSeries.X_ne_zero
    intro j
    rw [hw,coeff_succ_X_mul]
    exact ih w h₁ h₂ (fun l => congrFun (hf _ ⟨w,h₁,fun _ => rfl⟩ (fun i => by simp [h₂])) l) j

theorem observe_frac (hf : ∀ x ∈ liftSpace A, (∀ i, x (f i) = 0) → x = 0)
    (u : J → FieldSer) (hu : A.map frac *ᵥ u = 0) (ho : ∀ i, u (f i) = 0) : u = 0 := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite Ser⁰ u
  choose v hv using hb
  have he : frac ∘ v = (frac b.val) • u := funext fun i => (hv i).trans (Algebra.smul_def _ _)
  have hn : A *ᵥ v = 0 := by
    ext1 i
    apply fi
    rw [frac.map_mulVec,he,mulVec_smul,hu,smul_zero]
    simp
  have ht (i) : v (f i) = 0 := by
    apply fi
    simpa only [Function.comp_apply,Pi.smul_apply,ho,smul_zero,map_zero] using congrFun he (f i)
  have hx : v = 0 :=
    funext fun j => PowerSeries.ext fun n => (strip A f hf n v hn ht j).trans (map_zero _).symm
  have hy : (frac b.val) • u = 0 := by rw [← he,hx]; ext1; exact map_zero _
  exact (smul_eq_zero.mp hy).resolve_left (IsLocalization.map_units FieldSer b).ne_zero

theorem lift_dimension : nullity (A.map frac) ≤ finrank ℂ (liftSpace A) := by
  obtain ⟨d,hd,f,hf⟩ := observers (liftSpace A)
  let U := LinearMap.ker (A.map frac).mulVecLin
  let F : U →ₗ[FieldSer] (Fin d → FieldSer) := LinearMap.pi (fun i => (LinearMap.proj (f i)).comp U.subtype)
  have hi : Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro u hu
    exact Subtype.ext (observe_frac A f hf u.val u.property (congrFun hu))
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Fintype.card_fin,hd] at h
  exact h

end Hepta.Jet

