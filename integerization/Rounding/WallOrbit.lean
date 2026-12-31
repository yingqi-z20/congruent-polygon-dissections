module

public import Rounding.WallNull

/-! Delete all translates of the exceptional set under a countable
affine group. This also allows extra almost-everywhere hypotheses. -/

@[expose] public section
noncomputable section
namespace Rounding
open MeasureTheory Set

theorem affine_quasiMeasurePreserving (e : ℂ ≃ᵃ[ℝ] ℂ) :
    QuasiMeasurePreserving e volume volume := by
  have hdet : LinearMap.det (e.linear : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hl := Measure.LinearMap.quasiMeasurePreserving volume _ hdet
  have h (x : ℂ) : e x = e.linear x + e 0 := by
    simpa only [vadd_eq_add,add_zero] using e.map_vadd 0 x
  rw [show (e : ℂ → ℂ) = (fun y => y + e 0) ∘ (e.linear : ℂ → ℂ) from funext h]
  exact (measurePreserving_add_right volume _).quasiMeasurePreserving.comp hl

/-- A full-measure domain has a dense full-measure subset invariant
under any countable group of affine changes of coordinates. -/
theorem invariant_ae_domain (G : Subgroup (ℂ ≃ᵃ[ℝ] ℂ)) [Countable G]
    {D : Set ℂ} (hD : ∀ᵐ x ∂volume, x ∈ D) :
    ∃ E : Set ℂ, E ⊆ D ∧ Dense E ∧ (∀ᵐ x ∂volume, x ∈ E) ∧
      ∀ g ∈ G, MapsTo g E E := by
  have h : ∀ᵐ x ∂volume, ∀ e : G, e.val x ∈ D :=
    ae_all_iff.mpr (fun e => (affine_quasiMeasurePreserving e.val).ae hD)
  refine ⟨{x | ∀ e : G, e.val x ∈ D},fun _ hx => hx (1 : G),Measure.dense_of_ae h,h,?_⟩
  intro g hg x hx e
  exact hx (e * ⟨g,hg⟩)

/-- One invariant domain avoiding all nontrivial walls and all exceptional
cosets, even after any of the specified changes of coordinates. -/
theorem regular_invariant_domain {I J : Type*} [Countable I] [Countable J]
    (G : Subgroup (ℂ ≃ᵃ[ℝ] ℂ)) [Countable G]
    (l : I → (ℂ →ᵃ[ℝ] ℝ)) (g : J → (ℂ →ᵃ[ℝ] ℂ))
    (Γ : AddSubgroup ℂ) [Countable Γ] :
    ∃ D : Set ℂ, Dense D ∧ (∀ᵐ x ∂volume, x ∈ D) ∧
      (∀ x ∈ D, ∀ i, l i ≠ 0 → l i x ≠ 0) ∧
      (∀ x ∈ D, ∀ j, (g j).linear ≠ LinearMap.id → x - g j x ∉ Γ) ∧
      ∀ e ∈ G, MapsTo e D D := by
  obtain ⟨D,_,hD,hw,hg⟩ := regular_domain l g Γ
  obtain ⟨E,he,hd,ha,hinv⟩ := invariant_ae_domain G hD
  exact ⟨E,hd,ha,fun x hx => hw x (he hx),fun x hx => hg x (he hx),hinv⟩

end Rounding
