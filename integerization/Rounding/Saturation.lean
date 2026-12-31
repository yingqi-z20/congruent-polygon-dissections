module

public import Rounding.SaturationQuotient
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Lattice coordinates in lemma D of `families/整格坐标.md`.
The two periods need not be primitive in the ambient group. -/

@[expose] public section
noncomputable section
namespace Rounding
open Module

/-- A union of finitely many cosets of a locally finite subgroup
meets each bounded disk in finitely many points. -/
theorem finite_cosets_in_disk {Γ : AddSubgroup ℂ} (N : Submodule ℤ Γ)
    (hN : ∀ R : ℝ, {x : Γ | x ∈ N ∧ ‖(x : ℂ)‖ ≤ R}.Finite)
    (s : Set Γ) (hs : (N.mkQ '' s).Finite) (R : ℝ) :
    {x : Γ | x ∈ s ∧ ‖(x : ℂ)‖ ≤ R}.Finite := by
  let t (q : Γ ⧸ N) := {x : Γ | N.mkQ x = q ∧ ‖(x : ℂ)‖ ≤ R}
  have ht (q : Γ ⧸ N) : (t q).Finite := by
    obtain ⟨y,rfl⟩ := N.mkQ_surjective q
    apply Set.Finite.of_finite_image (f := fun x : Γ => x-y) ?_
      (fun _ _ _ _ he => sub_left_inj.mp he)
    apply (hN (R + ‖(y : ℂ)‖)).subset
    rintro _ ⟨x,⟨hx,hr⟩,rfl⟩
    refine ⟨(Submodule.Quotient.eq N).mp hx,?_⟩
    rw [AddSubgroup.coe_sub]
    exact (norm_sub_le _ _).trans (add_le_add_left hr _)
  apply (hs.biUnion (t := t) (fun q _ => ht q)).subset
  rintro x ⟨hx,hr⟩
  exact Set.mem_biUnion (Set.mem_image_of_mem N.mkQ hx) ⟨rfl,hr⟩

/-- The integral span of any two real-linearly independent periods
in the plane is discrete, also as a subgroup of Γ. -/
theorem period_span_in_disk {Γ : AddSubgroup ℂ} (v : Fin 2 → Γ)
    (hv : LinearIndependent ℝ (fun i => (v i : ℂ))) (R : ℝ) :
    {x : Γ | x ∈ Submodule.span ℤ (Set.range v) ∧ ‖(x : ℂ)‖ ≤ R}.Finite := by
  let f := Γ.subtype.toIntLinearMap
  have hv' : LinearIndependent ℝ (f ∘ v) := hv
  have he : Fintype.card (Fin 2) = finrank ℝ ℂ := by
    rw [Fintype.card_fin,Complex.finrank_real_complex]
  have hf := ZSpan.setFinite_inter (basisOfLinearIndependentOfCardEqFinrank hv' he)
    (s := Metric.closedBall (0 : ℂ) R) Metric.isBounded_closedBall
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, Set.range_comp,
    ← Submodule.map_span] at hf
  apply Set.Finite.of_finite_image (f := f) ?_ Γ.subtype_injective.injOn
  apply hf.subset
  rintro _ ⟨x,⟨hx,hr⟩,rfl⟩
  exact ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact hr,
    Submodule.mem_map_of_mem hx⟩

/-- The kernel contains both prescribed periods and has finite intersection
with every disk. No direct-summand hypothesis is imposed on their span. -/
theorem lattice_projection {d : ℕ} (Γ : AddSubgroup ℂ) [Module.Finite ℤ Γ]
    (h : Module.finrank ℤ Γ = d + 2) (a b : Γ)
    (hab : LinearIndependent ℝ ![(a : ℂ), (b : ℂ)]) :
    ∃ P : Γ →+ Grid d, Function.Surjective P ∧ P a = 0 ∧ P b = 0 ∧
      ∀ R : ℝ, {x : Γ | P x = 0 ∧ ‖(x : ℂ)‖ ≤ R}.Finite := by
  let v : Fin 2 → Γ := ![a,b]
  let f := Γ.subtype.toIntLinearMap
  have he : f ∘ v = ![(a : ℂ),(b : ℂ)] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  have hv : LinearIndependent ℝ (f ∘ v) := he.symm ▸ hab
  have hv' : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp f
    apply hv.restrict_scalars
    intro i j hij
    simpa only [zsmul_eq_mul,mul_one,Int.cast_inj] using hij
  let N := Submodule.span ℤ (Set.range v)
  have hN : finrank ℤ N = 2 := (finrank_span_eq_card hv').trans (Fintype.card_fin _)
  obtain ⟨P,hP,hk,ht⟩ := exists_grid_projection (d := d) N (hN.symm ▸ h)
  have hper (i : Fin 2) : P (v i) = 0 := by
    apply (hk _).mpr
    exact ⟨1,one_pos,by rw [one_smul]; exact Submodule.subset_span (Set.mem_range_self _)⟩
  exact ⟨P,hP,hper 0,hper 1,finite_cosets_in_disk N (period_span_in_disk v hv)
    (P.ker : Set Γ) ht⟩

end Rounding
