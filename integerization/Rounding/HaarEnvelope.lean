module

public import Rounding.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous upper and lower bounds for a bounded function continuous
almost everywhere. The upper envelope at slope n uses all values of the
function, including those on its exceptional null set. -/

@[expose] public section
noncomputable section
namespace Rounding.Haar
open MeasureTheory Filter Topology

variable {X : Type} [MetricSpace X]

private def envelope (f : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  sSup (Set.range (fun y => f y - (n : ℝ) * dist x y))

variable {f : X → ℝ} {K : ℝ}

private theorem envelope_le {n : ℕ} {x : X} {c : ℝ}
    (h : ∀ y, f y - (n : ℝ) * dist x y ≤ c) : envelope f n x ≤ c := by
  refine csSup_le ⟨_,x,rfl⟩ ?_
  rintro _ ⟨y,rfl⟩
  exact h y

private theorem le_envelope (hb : ∀ x, |f x| ≤ K) (n : ℕ) (x y : X) :
    f y - (n : ℝ) * dist x y ≤ envelope f n x := by
  refine le_csSup ⟨K, ?_⟩ ⟨y,rfl⟩
  rintro _ ⟨z,rfl⟩
  exact (sub_le_self _ (by positivity)).trans (abs_le.mp (hb z)).2

private theorem self_le_envelope (hb : ∀ x, |f x| ≤ K) (n : ℕ) (x : X) :
    f x ≤ envelope f n x := by
  simpa using le_envelope hb n x x

private theorem envelope_continuous (hb : ∀ x, |f x| ≤ K) (n : ℕ) :
    Continuous (envelope f n) := by
  have h (x z : X) : envelope f n x ≤ envelope f n z + n * dist x z := by
    apply envelope_le
    intro y
    have htri := mul_le_mul_of_nonneg_left (dist_triangle z x y)
      (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    rw [dist_comm z x] at htri
    linarith [le_envelope hb n z y]
  apply LipschitzWith.continuous (K := ⟨(n : ℝ), Nat.cast_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [Real.dist_eq, abs_sub_le_iff]
  change _ ≤ (n : ℝ) * _ ∧ _ ≤ (n : ℝ) * _
  have h' := h z x
  rw [dist_comm z x] at h'
  constructor <;> linarith [h x z]

private theorem envelope_tendsto (hb : ∀ x, |f x| ≤ K) (x : X) (hc : ContinuousAt f x) :
    Tendsto (fun n => envelope f n x) atTop (𝓝 (f x)) := by
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall fun n => ha.trans_le (self_le_envelope hb n x)
  intro a ha
  obtain ⟨b,hb₁,hb₂⟩ := exists_between ha
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hc (b-f x) (sub_pos.mpr hb₁)
  obtain ⟨m,hm⟩ := exists_nat_gt ((K-b)/δ)
  filter_upwards [eventually_ge_atTop m] with n hn
  apply lt_of_le_of_lt _ hb₂
  apply envelope_le
  intro y
  by_cases hy : dist y x < δ
  · have he := hclose hy
    rw [Real.dist_eq, abs_lt] at he
    exact (sub_le_self _ (by positivity)).trans (by linarith [he.2])
  · have hmn := (div_lt_iff₀ hδ).mp (hm.trans_le (Nat.cast_le.mpr hn))
    rw [dist_comm x y]
    have hd := mul_le_mul_of_nonneg_left (le_of_not_gt hy)
      (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    linarith [(abs_le.mp (hb y)).2]


variable [MeasurableSpace X]

/-- Continuous pointwise minorants and majorants with integrals arbitrarily
close to zero. -/
def Sandwiched (μ : Measure X) (f : X → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ l u : X → ℝ,
    Continuous l ∧ Continuous u ∧ (∀ x, l x ≤ f x ∧ f x ≤ u x) ∧
      -δ ≤ ∫ x, l x ∂μ ∧ (∫ x, u x ∂μ) ≤ δ

variable [BorelSpace X]

private theorem upper_ae (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hb : ∃ K : ℝ, ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂μ, ContinuousAt f x)
    (hz : (∫ x, f x ∂μ) = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x, f x ≤ u x) ∧ (∫ x, u x ∂μ) ≤ δ := by
  obtain ⟨K,hb⟩ := hb
  have bound (n : ℕ) (x : X) : ‖envelope f n x‖ ≤ K := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(abs_le.mp (hb x)).1.trans (self_le_envelope hb n x),
      envelope_le (fun y => (sub_le_self _ (by positivity)).trans (abs_le.mp (hb y)).2)⟩
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := envelope f) (f := f) (fun _ => K)
    (fun n => (envelope_continuous hb n).aestronglyMeasurable)
    (integrable_const K) (fun n => Eventually.of_forall (bound n))
    (hc.mono (fun x => envelope_tendsto hb x))
  rw [hz] at ht
  obtain ⟨n,hn⟩ := ((tendsto_order.mp ht).2 δ hδ).exists
  exact ⟨envelope f n, envelope_continuous hb n, self_le_envelope hb n, hn.le⟩

theorem sandwiched_ae (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hb : ∃ K : ℝ, ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂μ, ContinuousAt f x)
    (hz : (∫ x, f x ∂μ) = 0) : Sandwiched μ f := by
  intro δ hδ
  obtain ⟨u,hu,hu',hμu⟩ := upper_ae μ f hb hc hz δ hδ
  obtain ⟨K,hK⟩ := hb
  have hneg : ∀ x, |(-f) x| ≤ K := fun x => by simpa using hK x
  have hneg' : (∫ x, (-f) x ∂μ) = 0 := by simp [integral_neg, hz]
  obtain ⟨l,hl,hl',hμl⟩ := upper_ae μ (-f) ⟨K,hneg⟩
    (hc.mono (fun _ h => h.neg)) hneg' δ hδ
  refine ⟨-l,u,hl.neg,hu,fun x => ⟨?_,hu' x⟩,?_,hμu⟩
  · rw [Pi.neg_apply, neg_le]
    exact hl' x
  · simpa [integral_neg] using hμl

end Rounding.Haar
