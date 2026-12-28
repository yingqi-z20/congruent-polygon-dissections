module
public import Hepta.ThinSpectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section
noncomputable section
namespace Hepta.Pencil
open Complex Jet
open scoped ComplexConjugate

open Module Function

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] {ι : Type*} [Fintype ι]

/-- An injective member of a linear pencil bounds the number of distinct
parameters with nonzero kernels. The proof never expands a determinant. -/
theorem count (A B : E →ₗ[ℂ] E) (hinj : Injective A) (z : ι → ℂ) (hz : Injective z)
    (h : ∀ i, ∃ v : E, v ≠ 0 ∧ A v + z i • B v = 0) : Fintype.card ι ≤ finrank ℂ E := by
  obtain ⟨R,hR⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  choose v hv he using h
  let g := R.comp B
  let μ := fun i => -(z i)⁻¹
  have hμ : Injective μ := fun i j e => hz (inv_injective (neg_injective e))
  apply LinearIndependent.fintype_card_le_finrank
    (Module.End.eigenvectors_linearIndependent' g μ hμ v ?_)
  intro i
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hv i⟩
  have hh : v i + z i • g (v i) = 0 := by
    have := congrArg R (he i)
    rw [map_add,map_smul,← LinearMap.comp_apply,hR,map_zero] at this
    exact this
  have hn : z i ≠ 0 := by
    intro e;rw [e,zero_smul,add_zero] at hh;exact hv i hh
  have h₁ := eq_neg_of_add_eq_zero_right hh
  have h₂ := congrArg ((z i)⁻¹ • ·) h₁
  simpa only [μ,inv_smul_smul₀ hn,smul_neg,neg_smul] using h₂

theorem pencils (H : ℂ → E →ₗ[ℂ] E) (B : E →ₗ[ℂ] E)
    (he : ∀ z w v, H z v = H w v + (z-w) • B v) (a : ℂ) (ha : Injective (H a))
    (z : ι → ℂ) (hz : Injective z) (h : ∀ i, ∃ v : E, v ≠ 0 ∧ H (z i) v = 0) :
    Fintype.card ι ≤ finrank ℂ E := by
  apply count (H a) B ha (fun i => z i-a) (fun i j e => hz (sub_left_inj.mp e))
  intro i
  obtain ⟨v,hv,e⟩ := h i
  exact ⟨v,hv,(he _ _ _).symm.trans e⟩

end Hepta.Pencil

