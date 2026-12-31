module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Data.Set.Finite.Powerset

@[expose] public section

/-! A bounded finite intersection of affine half-planes is a finite convex
hull. An extreme point is uniquely determined by its tight constraints:
otherwise a chord through it could be extended a little farther without
violating any of the inequalities. -/

noncomputable section
namespace Rounding.Chamber
open scoped Classical
open Filter Topology Set AffineMap

variable {I : Type} (F : I → (ℂ →ᵃ[ℝ] ℝ))

def weak : Set ℂ := {x | ∀ i, 0 ≤ F i x}

def strict : Set ℂ := {x | ∀ i, 0 < F i x}

theorem isClosed_weak : IsClosed (weak F) := by
  rw [weak, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (F i).continuous_of_finiteDimensional

theorem convex_weak : Convex ℝ (weak F) := by
  rw [weak, ofPred_forall]
  exact convex_iInter fun i => (convex_Ici (𝕜 := ℝ) (0 : ℝ)).affine_preimage (F i)

theorem strict_subset : strict F ⊆ weak F :=
  fun _ hx i => (hx i).le

/-- A strictly feasible point suffices to approximate every point of the
weak system by strict solutions along a segment. -/
theorem closure_strict (hne : (strict F).Nonempty) : closure (strict F) = weak F := by
  refine Set.Subset.antisymm (closure_minimal (strict_subset F) (isClosed_weak F)) ?_
  obtain ⟨x, hx⟩ := hne
  intro y hy
  refine closure_mono ?_ (segment_subset_closure_openSegment (right_mem_segment ℝ x y))
  rw [openSegment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩ i
  rw [AffineMap.apply_lineMap, lineMap_apply_ring]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (hx i))
    (mul_nonneg ht.1.le (hy i))

variable [Finite I]

theorem isOpen_strict : IsOpen (strict F) := by
  rw [strict, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (F i).continuous_of_finiteDimensional

private theorem extend {x y : ℂ} (hx : x ∈ weak F)
    (hface : ∀ i, F i x = 0 → F i y = 0) :
    ∃ z ∈ weak F, x ∈ openSegment ℝ y z := by
  have h : ∀ᶠ t : ℝ in 𝓝 1, ∀ i, 0 ≤ F i (lineMap y x t) := by
    apply eventually_all.mpr
    intro i
    rcases lt_or_eq_of_le (hx i) with hpos | hzero
    · have hc := ((F i).continuous_of_finiteDimensional.comp
        (lineMap_continuous (R := ℝ) (p := y) (q := x))).tendsto' 1 (F i x)
        (by rw [Function.comp_apply, lineMap_apply_one])
      exact (hc.eventually_const_lt hpos).mono fun _ ht => ht.le
    · exact Eventually.of_forall fun t => by
        rw [AffineMap.apply_lineMap, hface i hzero.symm, ← hzero, lineMap_same_apply]
  obtain ⟨t, ht, hfeas⟩ := h.exists_gt
  have ht₀ : 0 < t := zero_lt_one.trans ht
  refine ⟨lineMap y x t, hfeas, ?_⟩
  have hi : t⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht₀, inv_lt_one_of_one_lt₀ ht⟩
  simpa only [lineMap_lineMap_right, inv_mul_cancel₀ ht₀.ne', lineMap_apply_one]
    using lineMap_mem_openSegment ℝ y (lineMap y x t) hi

theorem finite_extreme : ((weak F).extremePoints ℝ).Finite := by
  let face (x : ℂ) := {i | F i x = 0}
  refine Set.Finite.of_injOn (f := face) (Set.mapsTo_univ _ _) ?_ Set.finite_univ
  intro x hx y hy hxy
  obtain ⟨hx, hext⟩ := mem_extremePoints.mp hx
  obtain ⟨z, hz, hseg⟩ := extend F (y := y) hx
    (fun i hi => show i ∈ face y from hxy ▸ (show i ∈ face x from hi))
  exact (hext y (extremePoints_subset hy) z hz hseg).1.symm

theorem hull (hb : Bornology.IsBounded (weak F)) :
    ∃ V : Set ℂ, V.Finite ∧ weak F = convexHull ℝ V := by
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_weak F, hb⟩
  have hf := finite_extreme F
  exact ⟨_, hf, (closure_convexHull_extremePoints hc (convex_weak F)).symm.trans
    (hf.isClosed_convexHull ℝ).closure_eq⟩

end Rounding.Chamber
