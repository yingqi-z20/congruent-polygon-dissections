module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! Balance of the integrals in §1 of the exact balancing criterion.
The number of edge labels is finite. The source set itself need not
be finite since only the image of the label projection is used. -/

noncomputable section
namespace Rounding.Neutral
open MeasureTheory
open scoped Classical

variable {I S : Type} [Fintype I]

/-- Planar isometries, including translations and reflections, preserve
the volume used for the edge integrals. -/
theorem motion_preserving (T : ℂ ≃ᵢ ℂ) : MeasurePreserving T volume volume := by
  have h := (measurePreserving_add_left (volume : Measure ℂ) (T 0)).comp
    T.toRealLinearIsometryEquiv.measurePreserving
  have he : (fun x => T 0 + x) ∘ T.toRealLinearIsometryEquiv = T := by
    funext z
    rw [Function.comp_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply,add_sub_cancel]
  rwa [he] at h

private theorem total_zero (src : I → S) (D : I → ℂ → ℝ)
    (hrow : ∀ a, ∀ᵐ x ∂volume, (∑ i, if src i = a then D i x else 0) = 0) :
    ∀ᵐ x ∂volume, (∑ i, D i x) = 0 := by
  let L := Finset.univ.image src
  have hall : ∀ᵐ x ∂volume, ∀ a ∈ L, (∑ i, if src i = a then D i x else 0) = 0 :=
    (Filter.eventually_all_finset L).mpr fun a _ => hrow a
  filter_upwards [hall] with x hx
  have hmap (i : I) (hi : i ∈ Finset.univ) : src i ∈ L :=
    Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun i => D i x)]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.sum_filter]
  exact hx a ha

theorem integral_zero (src : I → S) (D : I → ℂ → ℝ)
    (hi : ∀ i, Integrable (D i) volume)
    (hrow : ∀ a, ∀ᵐ x ∂volume, (∑ i, if src i = a then D i x else 0) = 0)
    (ht : ∀ i j, ∃ T : ℂ → ℂ, MeasurePreserving T volume volume ∧
      ∀ᵐ x ∂volume, D i x = D j (T x)) :
    ∀ i, (∫ x, D i x ∂volume) = 0 := by
  intro i
  let _ : Nonempty I := ⟨i⟩
  have ht' (j : I) : (∫ x, D j x ∂volume) = ∫ x, D i x ∂volume := by
    obtain ⟨T,hT,h⟩ := ht j i
    have hm : AEStronglyMeasurable (D i) (Measure.map T volume) := by
      rw [hT.map_eq]
      exact (hi i).aestronglyMeasurable
    rw [integral_congr_ae (g := fun x => D i (T x)) h,
      ← integral_map hT.measurable.aemeasurable hm,hT.map_eq]
  have hsum : (∑ j, ∫ x, D j x ∂volume) = 0 := by
    rw [← integral_finsetSum _ (fun j _ => hi j)]
    rw [integral_congr_ae (g := fun _ => 0) (total_zero src D hrow)]
    exact MeasureTheory.integral_zero ..
  rw [Finset.sum_congr rfl (fun j _ => ht' j),Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem integral_sub_zero (src : I → S) (f w : I → ℂ → ℝ)
    (hf : ∀ i, Integrable (f i) volume) (hw : ∀ i, Integrable (w i) volume)
    (hrow : ∀ a, ∀ᵐ x ∂volume,
      (∑ i, if src i = a then f i x else 0) = ∑ i, if src i = a then w i x else 0)
    (ht : ∀ i j, ∃ T : ℂ → ℂ, MeasurePreserving T volume volume ∧
      ∀ᵐ x ∂volume, f i x = f j (T x) ∧ w i x = w j (T x)) :
    ∀ i, (∫ x, f i x - w i x ∂volume) = 0 := by
  refine integral_zero src (fun i x => f i x - w i x) (fun i => (hf i).sub (hw i)) ?_ ?_
  · intro a
    filter_upwards [hrow a] with x hx
    rw [← sub_eq_zero,← Finset.sum_sub_distrib] at hx
    refine Eq.trans ?_ hx
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  · intro i j
    obtain ⟨T,hT,h⟩ := ht i j
    exact ⟨T,hT,h.mono fun _ ⟨h₁,h₂⟩ => by rw [h₁,h₂]⟩

/-- The transitivity hypothesis in its geometric form. -/
theorem integral_motion_zero (src : I → S) (f w : I → ℂ → ℝ)
    (hf : ∀ i, Integrable (f i) volume) (hw : ∀ i, Integrable (w i) volume)
    (hrow : ∀ a, ∀ᵐ x ∂volume,
      (∑ i, if src i = a then f i x else 0) = ∑ i, if src i = a then w i x else 0)
    (ht : ∀ i j, ∃ T : ℂ ≃ᵢ ℂ,
      ∀ᵐ x ∂volume, f i x = f j (T x) ∧ w i x = w j (T x)) :
    ∀ i, (∫ x, f i x - w i x ∂volume) = 0 := by
  refine integral_sub_zero src f w hf hw hrow ?_
  intro i j
  obtain ⟨T,hT⟩ := ht i j
  exact ⟨T,motion_preserving T,hT⟩

end Rounding.Neutral
