module

public import Rounding.PolygonTestsProjection
public import Rounding.Tiling

@[expose] public section

/-! Membership of an arbitrary finite convex hull, including its boundary.
The unknowns are nonnegative barycentric weights. Their sum, and the real
and imaginary coordinates of their weighted sum, are the three equations. -/

noncomputable section
namespace Rounding
open Set
open scoped Classical

namespace Projection

theorem equations {ι α : Type} [Fintype ι] (s : Finset α) (A : ι → α → ℝ)
    (b : ι → ℂ →ᵃ[ℝ] ℝ) :
    Piecewise univ (fun x => ∃ w : α → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧
      ∀ i, ∑ v ∈ s, A i v * w v = b i x) := by
  let A' : ι ⊕ ι → α → ℝ := Sum.elim A (fun i v => -A i v)
  let b' : ι ⊕ ι → ℂ →ᵃ[ℝ] ℝ := Sum.elim b (fun i => -b i)
  refine Eq.mpr (congrArg (Piecewise univ) ?_) (piecewise s A' b')
  funext x
  apply propext
  constructor
  · rintro ⟨w, hw, he⟩
    refine ⟨w, hw, ?_⟩
    rintro (i | i)
    · exact (he i).le
    · change (∑ v ∈ s, -A i v * w v) ≤ -b i x
      simp only [neg_mul, Finset.sum_neg_distrib, he, le_refl]
  · rintro ⟨w, hw, he⟩
    refine ⟨w, hw, ?_⟩
    intro i
    refine le_antisymm ?_ ?_
    · exact he (.inl i)
    have h : (∑ v ∈ s, -A i v * w v) ≤ -b i x := he (.inr i)
    simpa only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] using h

private def coord : Option Bool → ℂ →ᵃ[ℝ] ℝ
  | none => AffineMap.const ℝ ℂ 1
  | some false => Complex.reLm.toAffineMap
  | some true => Complex.imLm.toAffineMap

private theorem weighted_sum (s : Finset ℂ) (w : ℂ → ℝ) (l : ℂ →ₗ[ℝ] ℝ) :
    (∑ v ∈ s, l v * w v) = l (∑ v ∈ s, w v • v) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem hull (s : Finset ℂ) : Piecewise univ (fun x => x ∈ convexHull ℝ (s : Set ℂ)) := by
  let A (i : Option Bool) (v : ℂ) := coord i v
  refine Eq.mpr (congrArg (Piecewise univ) ?_) (equations s A coord)
  funext x
  apply propext
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw, hsum, hx⟩
    refine ⟨w, hw, ?_⟩
    rintro (_ | (_ | _))
    · simpa only [A, coord, AffineMap.const_apply, one_mul] using hsum
    · exact (weighted_sum s w Complex.reLm).trans (congrArg Complex.reLm hx)
    · exact (weighted_sum s w Complex.imLm).trans (congrArg Complex.imLm hx)
  · rintro ⟨w, hw, he⟩
    refine ⟨w, hw, ?_, Complex.ext ?_ ?_⟩
    · simpa only [A, coord, AffineMap.const_apply, one_mul] using he none
    · exact (weighted_sum s w Complex.reLm).symm.trans (he (some false))
    · exact (weighted_sum s w Complex.imLm).symm.trans (he (some true))

end Projection

theorem Piecewise.convexHull {V : Set ℂ} (hv : V.Finite) :
    Piecewise univ (fun x => x ∈ _root_.convexHull ℝ V) := by
  simpa only [hv.coe_toFinset] using Projection.hull hv.toFinset

end Rounding
