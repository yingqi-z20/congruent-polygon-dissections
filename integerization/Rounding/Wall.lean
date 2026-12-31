module

public import Rounding.WallAnalysis
public import Rounding.WallExtension
public import Rounding.WallOrbit

/-! Analytic data for polygonal weights. On a full-measure test domain
one can use a boundedly supported, everywhere specified affine rule for
integration and periodization. Continuity is asserted for that extension. -/

@[expose] public section
noncomputable section
namespace Rounding
open MeasureTheory Set
variable {D : Set ℂ} {f : ℂ → ℝ}

/-- An everywhere specified representative of the rule, suitable for
applying the periodization and averaging theorem. -/
theorem Piecewise.analytic_extension (h : Piecewise D f)
    (hs : Bornology.IsBounded (Function.support f ∩ D)) (hD : ∀ᵐ x ∂volume, x ∈ D) :
    ∃ g : ℂ → ℝ, Piecewise univ g ∧ EqOn g f D ∧ g =ᵐ[volume] f ∧
      Bornology.IsBounded (Function.support g) ∧ (∃ K : ℝ, ∀ x, |g x| ≤ K) ∧
      Integrable g volume ∧ (∀ᵐ x ∂volume, ContinuousAt g x) ∧
      (∫ x, g x) = ∫ x, f x := by
  obtain ⟨g,hg,he,hb⟩ := h.bounded_extension hs
  have ha : g =ᵐ[volume] f := hD.mono (fun _ hx => he hx)
  exact ⟨g,hg,he,ha,hb,hg.bound,hg.integrable hb,hg.ae_continuous,integral_congr_ae ha⟩

theorem Piecewise.integrable_of_ae (h : Piecewise D f)
    (hs : Bornology.IsBounded (Function.support f ∩ D)) (hD : ∀ᵐ x ∂volume, x ∈ D) :
    Integrable f volume := by
  obtain ⟨_,_,_,ha,_,_,hi,_⟩ := h.analytic_extension hs hD
  exact hi.congr ha

/-- Finitely many labels and finitely many values per label turn strict
feasibility into a positive uniform two-sided margin on legal points. -/
theorem Piecewise.uniform_margin {I : Type*} [Finite I] {D : I → Set ℂ} {w : I → ℂ → ℝ}
    (h : ∀ i, Piecewise (D i) (w i)) (hw : ∀ i, ∀ x ∈ D i, 0 < w i x ∧ w i x < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ x ∈ D i, ε ≤ w i x ∧ w i x ≤ 1-ε := by
  classical
  let W := ⋃ i, w i '' D i
  have hW : W.Finite := finite_iUnion (fun i => (h i).finite_image)
  by_cases he : W.Nonempty
  · obtain ⟨b,hb⟩ := he
    obtain ⟨a,ha,hl⟩ := hW.toFinset.exists_min_image (fun x : ℝ => min x (1-x))
      ⟨b,hW.mem_toFinset.mpr hb⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hW.mem_toFinset.mp ha)
    obtain ⟨x,hx,rfl⟩ := hi
    have hp := hw i x hx
    refine ⟨_,lt_min hp.1 (sub_pos.mpr hp.2),?_⟩
    intro j y hy
    have hk := hl (w j y) (hW.mem_toFinset.mpr (mem_iUnion.mpr ⟨j,mem_image_of_mem _ hy⟩))
    exact ⟨(le_min_iff.mp hk).1,le_sub_comm.mp (le_min_iff.mp hk).2⟩
  · exact ⟨1,one_pos,fun i x hx => (he ⟨_,mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩⟩).elim⟩

end Rounding
