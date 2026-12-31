module

public import Rounding.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A common finite weighted sample for all translates of a finite family
of continuous functions. The averaging weights are the integrals of a
partition of unity subordinate to balls with centers in the dense range. -/

@[expose] public section
noncomputable section
namespace Rounding.Haar
open MeasureTheory Filter Topology Set

variable {X I T : Type} [MetricSpace X] [CompactSpace X]

private theorem hats (τ : T → X) (hd : DenseRange τ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (S : Finset T) (b : T → X → ℝ), (∀ t, Continuous (b t)) ∧
      (∀ t y, 0 ≤ b t y) ∧ (∀ y, (∑ t ∈ S, b t y) = 1) ∧
      ∀ t y, δ ≤ dist y (τ t) → b t y = 0 := by
  have cover : (Set.univ : Set X) ⊆ ⋃ t, Metric.ball (τ t) δ := by
    intro y _
    obtain ⟨t,ht⟩ := hd.exists_dist_lt y hδ
    exact mem_iUnion.mpr ⟨t,ht⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun t => Metric.ball (τ t) δ) (fun _ => Metric.isOpen_ball) cover
  let b (t : T) (y : X) := max 0 (δ - dist y (τ t))
  have hb (t : T) : Continuous (b t) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hn (t : T) (y : X) : 0 ≤ b t y := le_max_left ..
  have hs (y : X) : 0 < ∑ t ∈ S, b t y := by
    apply Finset.sum_pos' (fun t _ => hn t y)
    obtain ⟨t,ht,hy⟩ := mem_iUnion₂.mp (hS (mem_univ y))
    exact ⟨t,ht,lt_of_lt_of_le (sub_pos.mpr (Metric.mem_ball.mp hy)) (le_max_right ..)⟩
  refine ⟨S,fun t y => b t y / ∑ u ∈ S, b u y, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (hb t).div (continuous_finsetSum S (fun t _ => hb t)) (fun x => (hs x).ne')
  · exact fun t y => div_nonneg (hn t y) (hs y).le
  · intro y
    rw [← Finset.sum_div, div_self (hs y).ne']
  · intro t y h
    dsimp only
    rw [show b t y = 0 from max_eq_left (sub_nonpos.mpr h), zero_div]

variable [AddCommGroup X] [IsTopologicalAddGroup X] [Finite I]

private theorem radius (f : I → X → ℝ) (hf : ∀ i, Continuous (f i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : I) (x y z : X), dist y z < δ →
      |f i (x+y) - f i (x+z)| ≤ ε := by
  have hall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (i : I) (x y z : X), dist y z < δ →
      |f i (x+y) - f i (x+z)| ≤ ε := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun p : X × X => f i (p.1 + p.2)) :=
      (hf i).comp (continuous_fst.add continuous_snd)
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hc) ε hε
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with u hu
    intro x y z hyz
    have hdist : dist (x,y) (x,z) < δ := by
      simpa [Prod.dist_eq, max_eq_right dist_nonneg] using hyz.trans hu
    simpa only [Real.dist_eq] using (h hdist).le
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hpos.and hall).exists


variable [MeasurableSpace X] [BorelSpace X]

theorem continuous_average (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (τ : T → X) (hd : DenseRange τ) (f : I → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset T) (w : T → ℝ), (∀ t ∈ S, 0 ≤ w t) ∧
      (∑ t ∈ S, w t) = 1 ∧ ∀ (x : X) (i : I),
        |(∑ t ∈ S, w t * f i (x + τ t)) - (∫ y, f i y ∂μ)| ≤ ε := by
  obtain ⟨δ,hδ,hu⟩ := radius f hf ε hε
  obtain ⟨S,b,hb,hn,hS,hs⟩ := hats τ hd δ hδ
  have ib (t : T) : Integrable (b t) μ :=
    (hb t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨S, fun t => ∫ y, b t y ∂μ, fun t _ => integral_nonneg (hn t), ?_, ?_⟩
  · rw [← integral_finsetSum S (fun t _ => ib t)]
    simp [hS]
  intro x i
  let g (t : T) (y : X) := b t y * f i (x + τ t)
  have ig (t : T) (_ : t ∈ S) : Integrable (g t) μ := (ib t).mul_const _
  have ix : Integrable (fun y => f i (x+y)) μ :=
    ((hf i).comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff (y : X) : ‖(∑ t ∈ S, g t y) - f i (x+y)‖ ≤ ε := by
    have he : (∑ t ∈ S, g t y) - f i (x+y) =
        ∑ t ∈ S, b t y * (f i (x + τ t) - f i (x+y)) := by
      simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hS, one_mul]
    rw [Real.norm_eq_abs, he]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ t ∈ S, b t y * ε := by
        apply Finset.sum_le_sum
        intro t _
        by_cases h : δ ≤ dist y (τ t)
        · simp [hs t y h]
        rw [abs_mul, abs_of_nonneg (hn t y), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hu i x y (τ t) (lt_of_not_ge h)) (hn t y)
      _ = ε := by rw [← Finset.sum_mul, hS, one_mul]
  have e := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hdiff)
  rw [integral_sub (integrable_finsetSum S ig) ix, integral_finsetSum S ig,
    integral_add_left_eq_self, Real.norm_eq_abs, probReal_univ, mul_one] at e
  simpa only [g, integral_mul_const] using e

end Rounding.Haar
