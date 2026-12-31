module

public import Rounding.HaarEnvelope
public import Rounding.HaarWeights

/-! Finite averaging along a dense subgroup of a compact group.
A single probability vector works for every point and every function
in the given family. No translation invariance of the metric is needed. -/

@[expose] public section
noncomputable section
namespace Rounding.Haar
open MeasureTheory Filter Topology
variable {X I : Type} {d : ℕ}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

variable [AddCommGroup X] [IsTopologicalAddGroup X] [CompactSpace X] [Finite I]

theorem finite_average (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] (τ : Grid d →+ X) (hd : DenseRange τ) (H : I → X → ℝ)
    (hs : ∀ i, Sandwiched μ (H i)) (η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset (Grid d)) (w : Grid d → ℝ),
      (∀ t ∈ S, 0 ≤ w t) ∧ (∑ t ∈ S, w t) = 1 ∧
      ∀ (x : X) (i : I), |∑ t ∈ S, w t * H i (x + τ t)| ≤ η := by
  have hδ : 0 < η / 2 := half_pos hη
  choose l u h using fun i => hs i (η / 2) hδ
  let f (i : I × Bool) := if i.2 then u i.1 else l i.1
  have hf (i : I × Bool) : Continuous (f i) := by
    unfold f
    split
    · exact (h i.1).2.1
    · exact (h i.1).1
  obtain ⟨S,w,hn,hw,happrox⟩ := continuous_average μ τ hd f hf (η/2) hδ
  refine ⟨S,w,hn,hw,?_⟩
  intro x i
  obtain ⟨_,_,hi,hl,hu⟩ := h i
  have hl' : |(∑ t ∈ S, w t * l i (x + τ t)) - (∫ y, l i y ∂μ)| ≤ η/2 :=
    happrox x (i,false)
  have hu' : |(∑ t ∈ S, w t * u i (x + τ t)) - (∫ y, u i y ∂μ)| ≤ η/2 :=
    happrox x (i,true)
  apply abs_le.mpr
  constructor
  · apply le_trans _ (Finset.sum_le_sum (s := S)
      (fun t ht => mul_le_mul_of_nonneg_left (hi (x+τ t)).1 (hn t ht)))
    linarith [(abs_le.mp hl').1]
  · apply (Finset.sum_le_sum (s := S)
      (fun t ht => mul_le_mul_of_nonneg_left (hi (x+τ t)).2 (hn t ht))).trans
    linarith [(abs_le.mp hu').2]

theorem finite_average_ae (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] (τ : Grid d →+ X) (hd : DenseRange τ) (H : I → X → ℝ)
    (hb : ∀ i, ∃ K : ℝ, ∀ x, |H i x| ≤ K)
    (hc : ∀ i, ∀ᵐ x ∂μ, ContinuousAt (H i) x) (hz : ∀ i, (∫ x, H i x ∂μ) = 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset (Grid d)) (w : Grid d → ℝ),
      (∀ t ∈ S, 0 ≤ w t) ∧ (∑ t ∈ S, w t) = 1 ∧
      ∀ (x : X) (i : I), |∑ t ∈ S, w t * H i (x + τ t)| ≤ η :=
  finite_average μ τ hd H (fun i => sandwiched_ae μ (H i) (hb i) (hc i) (hz i)) η hη

end Rounding.Haar

namespace Rounding.Haar
open MeasureTheory Topology

variable {X I : Type} {d : ℕ} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable [AddCommGroup X] [IsTopologicalAddGroup X] [CompactSpace X] [Finite I]

/-- Topological version with no specified metric on the group. -/
theorem finite_average_metrizable (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] (τ : Grid d →+ X) (hd : DenseRange τ) (H : I → X → ℝ)
    (hb : ∀ i, ∃ K : ℝ, ∀ x, |H i x| ≤ K)
    (hc : ∀ i, ∀ᵐ x ∂μ, ContinuousAt (H i) x) (hz : ∀ i, (∫ x, H i x ∂μ) = 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset (Grid d)) (w : Grid d → ℝ),
      (∀ t ∈ S, 0 ≤ w t) ∧ (∑ t ∈ S, w t) = 1 ∧
      ∀ (x : X) (i : I), |∑ t ∈ S, w t * H i (x + τ t)| ≤ η := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact finite_average_ae μ τ hd H hb hc hz η hη

end Rounding.Haar
