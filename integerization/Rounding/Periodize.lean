module

public import Rounding.PeriodizeMeasure
public import Rounding.CompactLattice
public import Rounding.Haar

/-! The finite averaging step for functions obtained by periodizing
plane displacements along a full lattice. -/

@[expose] public section
noncomputable section
namespace Rounding
open MeasureTheory

variable {L : AddSubgroup ℂ}

theorem periodize_average {I : Type} [Finite I] {d : ℕ}
    (hL : LatticeFacts L) (τ : Grid d →+ (ℂ ⧸ L)) (hd : DenseRange τ)
    (D : I → ℂ → ℝ) (hb : ∀ i, ∃ K : ℝ, ∀ x, |D i x| ≤ K)
    (hs : ∀ i, Bornology.IsBounded (Function.support (D i)))
    (hi : ∀ i, Integrable (D i) volume)
    (hc : ∀ i, ∀ᵐ x ∂volume, ContinuousAt (D i) x)
    (hz : ∀ i, (∫ x, D i x ∂volume) = 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset (Grid d)) (w : Grid d → ℝ),
      (∀ t ∈ S, 0 ≤ w t) ∧ (∑ t ∈ S, w t) = 1 ∧
      ∀ (x : ℂ ⧸ L) (i : I), |∑ t ∈ S, w t * periodize L (D i) (x + τ t)| ≤ η := by
  let _ := hL.countable
  let _ := hL.compact
  let _ := hL.metrizable
  obtain ⟨F,_,hF,hfd,_⟩ := hL.domain
  let μ := periodMeasure L F
  have : IsProbabilityMeasure μ := period_probability hF hfd
  have : μ.IsAddLeftInvariant := period_invariant hfd
  have e (i : I) := periodize_data hL.finite hF hfd (hb i) (hs i) (hi i) (hc i) (hz i)
  exact Haar.finite_average_metrizable μ τ hd (fun i => periodize L (D i))
    (fun i => (e i).2.2.1) (fun i => (e i).2.2.2.1) (fun i => (e i).2.2.2.2) η hη

end Rounding
