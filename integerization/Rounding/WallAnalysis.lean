module

public import Rounding.WallNull
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Affine truth patterns are measurable. Off the finite union of
nontrivial walls the entire pattern is constant in a neighborhood. -/

@[expose] public section
noncomputable section
namespace Rounding
open MeasureTheory Set Filter Topology
variable {α : Type*} {f : ℂ → α}

theorem Wall.measurable_pattern (s : Finset (ℂ →ᵃ[ℝ] ℝ)) (p : Set s) :
    MeasurableSet {x | pattern s x = p} := by
  have he : {x | pattern s x = p} = ⋂ l : s, {x | 0 < l.val x ↔ l ∈ p} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact Set.ext_iff
  rw [he]
  apply MeasurableSet.iInter
  intro l
  have h := l.val.continuous_of_finiteDimensional
  by_cases hl : l ∈ p
  · simp only [hl, iff_true]
    exact (isOpen_lt continuous_const h).measurableSet
  · simp only [hl, iff_false, not_lt]
    exact (isClosed_le h continuous_const).measurableSet

theorem Piecewise.measurable [MeasurableSpace α] (h : Piecewise univ f) : Measurable f := by
  obtain ⟨s,hs⟩ := h
  let G := Wall.table s univ f (f 0)
  have he (x : ℂ) : G (Wall.pattern s x) = f x :=
    Wall.table_eq s (f 0) hs (mem_univ x)
  intro b _
  have eq : f ⁻¹' b = ⋃ p ∈ G ⁻¹' b, {x | Wall.pattern s x = p} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun hx => ⟨_,(he x).symm ▸ hx,rfl⟩, by rintro ⟨_,hp,rfl⟩; rwa [he] at hp⟩
  rw [eq]
  exact (Set.toFinite _).measurableSet_biUnion (fun p _ => Wall.measurable_pattern s p)

theorem Piecewise.ae_locally_constant (h : Piecewise univ f) :
    ∀ᵐ x ∂volume, ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨s,hs⟩ := h
  filter_upwards [ae_walls (fun l : s => l.val)] with x hx
  have hp : ∀ᶠ y in 𝓝 x, ∀ l ∈ s, 0 < l y ↔ 0 < l x := by
    apply (Finset.eventually_all s).mpr
    intro l hl
    by_cases hz : l = 0
    · subst l
      exact Eventually.of_forall (fun _ => Iff.rfl)
    have hc : ContinuousAt l x := l.continuous_of_finiteDimensional.continuousAt
    rcases lt_or_gt_of_ne (hx ⟨l,hl⟩ hz) with hn|hn
    · filter_upwards [hc.eventually_lt continuousAt_const hn] with y hy
      exact iff_of_false (not_lt.mpr hy.le) (not_lt.mpr hn.le)
    · filter_upwards [continuousAt_const.eventually_lt hc hn] with y hy
      exact iff_of_true hy hn
  exact hp.mono (fun y hy => hs y (mem_univ _) x (mem_univ _) hy)

theorem Piecewise.ae_continuous [TopologicalSpace α]
    (h : Piecewise univ f) : ∀ᵐ x ∂volume, ContinuousAt f x :=
  h.ae_locally_constant.mono (fun _ hx => EventuallyEq.continuousAt hx)

theorem Piecewise.integrable {f : ℂ → ℝ} (h : Piecewise univ f)
    (hs : Bornology.IsBounded (Function.support f)) : Integrable f volume := by
  obtain ⟨K,hK⟩ := h.bound
  apply (integrableOn_iff_integrable_of_support_subset (Subset.refl _)).mp
  exact IntegrableOn.of_bound hs.measure_lt_top h.measurable.aestronglyMeasurable K
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)

end Rounding
