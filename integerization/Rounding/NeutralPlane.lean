module

public import Rounding.NeutralAverage

@[expose] public section

/-! A simultaneous action on labels and planar points. Strictness
and the zero extension are required only almost everywhere. -/

noncomputable section
namespace Rounding.Neutral
open MeasureTheory
open scoped Classical

variable (G : Type) [Group G] [Fintype G] {I : Type} [MulAction G I] [MulAction G ℂ]

def symmetrize (w : I → ℂ → ℝ) (i : I) (x : ℂ) : ℝ :=
  average G (fun p : I × ℂ => w p.1 p.2) (i,x)

theorem symmetrize_invariant (w : I → ℂ → ℝ) (g : G) (i : I) (x : ℂ) :
    symmetrize G w (g • i) (g • x) = symmetrize G w i x :=
  average_invariant G (fun p : I × ℂ => w p.1 p.2) g (i,x)

theorem symmetrize_integrable (w : I → ℂ → ℝ)
    (hμ : ∀ g : G, MeasurePreserving (fun x : ℂ => g • x) volume volume)
    (hw : ∀ i, Integrable (w i) volume) (i : I) :
    Integrable (symmetrize G w i) volume := by
  have hi (g : G) (_ : g ∈ Finset.univ) :
      Integrable (fun x : ℂ => w (g • i) (g • x)) volume :=
    (hμ g).integrable_comp_of_integrable (hw _)
  exact (integrable_finsetSum _ hi).div_const (Fintype.card G : ℝ)

variable [Fintype I]

theorem symmetrize_legal (w : I → ℂ → ℝ) (legal : I → Set ℂ)
    (hμ : ∀ g : G, MeasurePreserving (fun x : ℂ => g • x) volume volume)
    (hl : ∀ (g : G) (i : I), ∀ᵐ x ∂volume, g • x ∈ legal (g • i) ↔ x ∈ legal i)
    (hf : ∀ i, (w i '' legal i).Finite)
    (hs : ∀ i, ∀ᵐ x ∂volume, x ∈ legal i → 0 < w i x ∧ w i x < 1)
    (hz : ∀ i, ∀ᵐ x ∂volume, x ∉ legal i → w i x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ i, ∀ᵐ x ∂volume,
      (x ∈ legal i → ε ≤ symmetrize G w i x ∧ symmetrize G w i x ≤ 1-ε) ∧
      (x ∉ legal i → symmetrize G w i x = 0) := by
  obtain ⟨ε,hε,hhalf,h⟩ := finite_slack_ae w legal hf hs
  refine ⟨ε,hε,hhalf,fun i => ?_⟩
  have hgood (g : G) : ∀ᵐ x ∂volume,
      (x ∈ legal i → ε ≤ w (g • i) (g • x) ∧ w (g • i) (g • x) ≤ 1-ε) ∧
      (x ∉ legal i → w (g • i) (g • x) = 0) := by
    filter_upwards [hl g i,(hμ g).quasiMeasurePreserving.ae (h (g • i)),
      (hμ g).quasiMeasurePreserving.ae (hz (g • i))] with x he hu hv
    exact ⟨fun hx => hu (he.mpr hx),fun hx => hv (mt he.mp hx)⟩
  filter_upwards [ae_all_iff.mpr hgood] with x hx
  constructor
  · exact fun ha => average_bounds G (fun p : I × ℂ => w p.1 p.2) (i,x) (fun g => (hx g).1 ha)
  · exact fun ha => average_zero G (fun p : I × ℂ => w p.1 p.2) (i,x) (fun g => (hx g).2 ha)

end Rounding.Neutral
