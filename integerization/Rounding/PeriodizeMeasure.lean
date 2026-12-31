module

public import Rounding.PeriodizeBasic

/-! The projection of normalized area on a bounded fundamental domain
is a translation-invariant probability measure. A periodized function
has the normalized integral of the original function. -/

@[expose] public section
noncomputable section
namespace Rounding
open MeasureTheory Set
open scoped ENNReal
variable {L : AddSubgroup ℂ} {F : Set ℂ} {D : ℂ → ℝ}
open Filter Topology

def periodArea (L : AddSubgroup ℂ) (F : Set ℂ) : Measure (ℂ ⧸ L) :=
  (volume.restrict F).map QuotientAddGroup.mk

def periodMeasure (L : AddSubgroup ℂ) (F : Set ℂ) : Measure (ℂ ⧸ L) :=
  (volume F)⁻¹ • periodArea L F

variable [Countable L] [TopologicalSpace.MetrizableSpace (ℂ ⧸ L)]

theorem period_probability (hF : Bornology.IsBounded F)
    (hfd : IsAddFundamentalDomain L F volume) :
    IsProbabilityMeasure (periodMeasure L F) := by
  have h₀ : volume F ≠ 0 := hfd.measure_ne_zero (NeZero.ne _)
  have ht : volume F ≠ ∞ := hF.measure_lt_top.ne
  have hm : Measurable (QuotientAddGroup.mk : ℂ → ℂ ⧸ L) :=
    QuotientAddGroup.continuous_mk.measurable
  constructor
  rw [periodMeasure, periodArea, smul_apply, Measure.map_apply hm MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel h₀ ht

theorem period_invariant (hfd : IsAddFundamentalDomain L F volume) :
    (periodMeasure L F).IsAddLeftInvariant := by
  have hd := fundamental_op hfd
  have hdom : HasAddFundamentalDomain L.op ℂ volume := hd.hasAddFundamentalDomain volume
  have hq : AddQuotientMeasureEqMeasurePreimage (G := L.op) volume (periodArea L F) :=
    hd.addQuotientMeasureEqMeasurePreimage_addQuotientMeasure
  have hm : (periodArea L F).IsAddLeftInvariant :=
    AddQuotientMeasureEqMeasurePreimage.addInvariantMeasure_quotient volume
  unfold periodMeasure
  infer_instance

omit [TopologicalSpace.MetrizableSpace (ℂ ⧸ L)] in
private theorem period_ae_plane
    (hL : ∀ s : Set ℂ, Bornology.IsBounded s → (s ∩ (L : Set ℂ)).Finite)
    (hs : Bornology.IsBounded (Function.support D))
    (hc : ∀ᵐ x ∂volume, ContinuousAt D x) :
    ∀ᵐ x : ℂ ∂volume, ContinuousAt (periodize L D) (QuotientAddGroup.mk x) := by
  have hall : ∀ᵐ x : ℂ ∂volume, ∀ l : L, ContinuousAt D (x + (l : ℂ)) := by
    rw [ae_all_iff]
    exact fun l => (measurePreserving_add_right volume (l : ℂ)).quasiMeasurePreserving.ae hc
  filter_upwards [hall] with x hx
  let π : ℂ → ℂ ⧸ L := QuotientAddGroup.mk
  have hm : Filter.map π (𝓝 x) = 𝓝 (π x) :=
    QuotientAddGroup.isOpenMap_coe.map_nhds_eq QuotientAddGroup.continuous_mk.continuousAt
  change Tendsto (periodize L D) (𝓝 (π x)) (𝓝 (periodize L D (π x)))
  rw [← hm]
  apply Filter.tendsto_map'
  obtain ⟨t,ht⟩ := periodize_finite hL hs (Metric.ball x 1) Metric.isBounded_ball
  have he : periodize L D ∘ π =ᶠ[𝓝 x] fun z => ∑ l ∈ t, D (z + (l : ℂ)) :=
    by filter_upwards [Metric.ball_mem_nhds x one_pos] with z hz using ht z hz
  have hcont : ContinuousAt (fun z => ∑ l ∈ t, D (z + (l : ℂ))) x :=
    tendsto_finsetSum _ (fun l _ => (hx l).comp' (f := fun z => z + (l : ℂ))
      (continuousAt_id.add_const (l : ℂ)))
  exact hcont.congr_of_eventuallyEq he


theorem period_ae_area
    (hL : ∀ s : Set ℂ, Bornology.IsBounded s → (s ∩ (L : Set ℂ)).Finite)
    (hs : Bornology.IsBounded (Function.support D))
    (hc : ∀ᵐ x ∂volume, ContinuousAt D x) (F : Set ℂ) :
    ∀ᵐ z ∂periodArea L F, ContinuousAt (periodize L D) z := by
  have hm : Measurable (QuotientAddGroup.mk : ℂ → ℂ ⧸ L) :=
    QuotientAddGroup.continuous_mk.measurable
  rw [periodArea, ae_map_iff hm.aemeasurable (measurableSet_of_continuousAt _)]
  exact ae_restrict_of_ae (period_ae_plane hL hs hc)

theorem period_integral (hfd : IsAddFundamentalDomain L F volume)
    (hi : Integrable D volume)
    (hc : ∀ᵐ z ∂periodArea L F, ContinuousAt (periodize L D) z) :
    (∫ z, periodize L D z ∂periodMeasure L F) =
      ((volume F)⁻¹).toReal * ∫ x, D x ∂volume := by
  let S := {z | ContinuousAt (periodize L D) z}
  have hmeas : AEStronglyMeasurable (periodize L D) (periodArea L F) := by
    have hS : ContinuousOn (periodize L D) S :=
      continuousOn_of_forall_continuousAt (fun _ hz => hz)
    have hae : ∀ᵐ z ∂periodArea L F, z ∈ S := hc
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hS.aestronglyMeasurable (measurableSet_of_continuousAt _)
  rw [periodMeasure, integral_smul_measure]
  have h : (∫ x, D x ∂volume) = ∫ z, periodize L D z ∂periodArea L F :=
    QuotientAddGroup.integral_eq_integral_automorphize (fundamental_op hfd) hi hmeas
  rw [h, smul_eq_mul]

theorem periodize_data [CompactSpace (ℂ ⧸ L)]
    (hL : ∀ s : Set ℂ, Bornology.IsBounded s → (s ∩ (L : Set ℂ)).Finite)
    (hF : Bornology.IsBounded F) (hfd : IsAddFundamentalDomain L F volume)
    (hb : ∃ K : ℝ, ∀ x, |D x| ≤ K) (hs : Bornology.IsBounded (Function.support D))
    (hi : Integrable D volume) (hc : ∀ᵐ x ∂volume, ContinuousAt D x)
    (hz : (∫ x, D x ∂volume) = 0) :
    IsProbabilityMeasure (periodMeasure L F) ∧ (periodMeasure L F).IsAddLeftInvariant ∧
      (∃ K : ℝ, ∀ x, |periodize L D x| ≤ K) ∧
      (∀ᵐ x ∂periodMeasure L F, ContinuousAt (periodize L D) x) ∧
      (∫ x, periodize L D x ∂periodMeasure L F) = 0 := by
  have he := period_ae_area hL hs hc F
  refine ⟨period_probability hF hfd, period_invariant hfd, periodize_bounded hL hb hs,
    he.filter_mono Measure.smul_absolutelyContinuous.ae_le, ?_⟩
  rw [period_integral hfd hi he, hz, mul_zero]

end Rounding
