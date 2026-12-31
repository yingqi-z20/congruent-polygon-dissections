module

public import Rounding.WallBasic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Null exceptional sets. Vector-valued affine walls cover both proper
lines and isolated points, including the fixed-coset exceptions. -/

@[expose] public section
noncomputable section
namespace Rounding
open MeasureTheory Filter Topology Set

theorem ae_affine_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : ℂ →ᵃ[ℝ] E) (h : l ≠ 0) : ∀ᵐ x ∂volume, l x ≠ 0 := by
  let Z := (affineSpan ℝ ({0} : Set E)).comap l
  have he (x : ℂ) : x ∈ Z ↔ l x = 0 :=
    AffineSubspace.mem_comap.trans (AffineSubspace.mem_affineSpan_singleton ℝ E)
  have hn : Z ≠ ⊤ := by
    intro hz
    apply h
    exact AffineMap.ext (fun x => (he x).mp (hz.symm ▸ AffineSubspace.mem_top ℝ ℂ x))
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume Z hn)
  exact fun x hx => (he x).mpr (not_ne_iff.mp hx)

theorem ae_affine_walls {I E : Type*} [Countable I] [AddCommGroup E] [Module ℝ E]
    (l : I → (ℂ →ᵃ[ℝ] E)) : ∀ᵐ x ∂volume, ∀ i, l i ≠ 0 → l i x ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  by_cases h : l i = 0
  · exact Eventually.of_forall (fun _ hn => (hn h).elim)
  · exact (ae_affine_ne_zero _ h).mono (fun _ hx _ => hx)

theorem ae_walls {I : Type*} [Countable I] (l : I → (ℂ →ᵃ[ℝ] ℝ)) :
    ∀ᵐ x ∂volume, ∀ i, l i ≠ 0 → l i x ≠ 0 := ae_affine_walls l

/-- Avoid x - g(x) in the countable group simultaneously for all maps
with nonidentity linear part, including reflections. -/
theorem ae_displacements {J : Type*} [Countable J] (g : J → (ℂ →ᵃ[ℝ] ℂ))
    (Γ : AddSubgroup ℂ) [Countable Γ] :
    ∀ᵐ x ∂volume, ∀ j, (g j).linear ≠ LinearMap.id → x - g j x ∉ Γ := by
  let l (t : J × Γ) := AffineMap.id ℝ ℂ - g t.1 - AffineMap.const ℝ ℂ (t.2 : ℂ)
  filter_upwards [ae_affine_walls l] with x hx
  intro j hj h
  let v : Γ := ⟨x - g j x,h⟩
  have hn : l (j,v) ≠ 0 := by
    intro he
    have he' := congrArg (fun f : ℂ →ᵃ[ℝ] ℂ => f.linear) he
    simp only [l, AffineMap.sub_linear, AffineMap.id_linear, AffineMap.const_linear,
      sub_zero, AffineMap.zero_linear, sub_eq_zero] at he'
    exact hj he'.symm
  exact hx (j,v) hn (sub_self _)

theorem regular_domain {I J : Type*} [Countable I] [Countable J]
    (l : I → (ℂ →ᵃ[ℝ] ℝ)) (g : J → (ℂ →ᵃ[ℝ] ℂ))
    (Γ : AddSubgroup ℂ) [Countable Γ] :
    ∃ D : Set ℂ, Dense D ∧ (∀ᵐ x ∂volume, x ∈ D) ∧
      (∀ x ∈ D, ∀ i, l i ≠ 0 → l i x ≠ 0) ∧
      (∀ x ∈ D, ∀ j, (g j).linear ≠ LinearMap.id → x - g j x ∉ Γ) := by
  have h := (ae_walls l).and (ae_displacements g Γ)
  exact ⟨_,Measure.dense_of_ae h,h,fun _ hx => hx.1,fun _ hx => hx.2⟩

end Rounding
