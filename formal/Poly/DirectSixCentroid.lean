/- Generalized from ../../heptagon5/formal/Hepta/Centroid.lean.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.SectorLiftArea
public import Poly.OrbitMotion
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! The first moment of any regular polygon vanishes. In an actual
congruent dissection the images of the prototype centroid sum to zero.
This also applies to orientation-reversing placements. -/

noncomputable section
namespace Poly
open Hepta Set Complex Function MeasureTheory Common
open scoped ComplexConjugate ENNReal

variable {n k : ℕ}

private theorem planar_motion (g : Iso) : MeasurePreserving g volume volume := by
  have h := (measurePreserving_add_left (volume : Measure ℂ) (g 0)).comp
    g.toRealLinearIsometryEquiv.measurePreserving
  have he : (fun x => g 0 + x) ∘ g.toRealLinearIsometryEquiv = g := by
    funext z
    rw [comp_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply,add_sub_cancel]
  rwa [he] at h

theorem frame_integral (hn : 2 ≤ n) : (∫ z in frame n 1, z) = 0 := by
  let a : Bool × Fin n := (false,⟨1,hn⟩)
  let g := sym n a
  have h := (planar_motion g).setIntegral_image_emb g.toHomeomorph.measurableEmbedding
    (fun z => z) (frame n 1)
  change (∫ z in sym n a '' frame n 1, z) = ∫ z in frame n 1, sym n a z at h
  have hp : 0 < n := by omega
  have he (z) : sym n a z = root n * z := by simp [a,sym_apply]
  rw [sym_frame hp] at h
  conv_rhs at h => arg 2; ext z; rw [he z]
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,← h,sub_self] :
    (root n-1)*(∫ z in frame n 1, z) = 0)).resolve_left
      (sub_ne_zero.mpr ((root_primitive hp).ne_one (by omega)))

namespace Dissection
variable (D : Dissection n k)

theorem sum_integral (hn : 2 ≤ n) : (∑ i, ∫ z in D.P, D.f i z) = 0 := by
  have hd : Pairwise (AEDisjoint volume on D.part) := by
    intro i j hij
    refine measure_mono_null ?_ (measure_union_null (region_boundary_null (D.region i))
      (region_boundary_null (D.region j)))
    rintro z ⟨hz,hw⟩
    by_cases h : z ∈ interior (D.part i)
    · exact Or.inr ⟨hw,disjoint_left.mp (D.apart hij) h⟩
    · exact Or.inl ⟨hz,h⟩
  have hb : IsCompact (⋃ i, D.part i) := isCompact_iUnion fun i => region_compact (D.region i)
  have h := integral_iUnion_ae
    (fun i => (D.region i).closed.measurableSet.nullMeasurableSet) hd
    (continuous_id.continuousOn.integrableOn_compact hb)
  change (∫ z in ⋃ i, D.part i, z) = ∑' i, ∫ z in D.part i, z at h
  rw [show (⋃ i, D.part i) = _ from D.cover,frame_integral hn,tsum_fintype] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
  exact ((planar_motion (D.f i)).setIntegral_image_emb
    (D.f i).toHomeomorph.measurableEmbedding (fun z => z) D.P).symm

def centroid : ℂ := (∫ z in D.P, z) / (volume.real D.P : ℂ)

theorem sum_centroid (hn : 2 ≤ n) : ∑ i, D.f i D.centroid = 0 := by
  have hc := region_compact D.shape
  have h : (volume.real D.P : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior D.thick).ne'
      hc.measure_lt_top.ne).ne'
  apply mul_left_cancel₀ h
  rw [mul_zero,Finset.mul_sum,← D.sum_integral hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨u,b,he⟩ := iso_form (D.f i)
  have ha : IntegrableOn (fun _ : ℂ => D.f i 0) D.P :=
    continuous_const.continuousOn.integrableOn_compact hc
  have hb : IntegrableOn (fun z => (u:ℂ) * if b then conj z else z) D.P := by
    cases b <;> apply ContinuousOn.integrableOn_compact hc <;> simp <;> fun_prop
  rw [he D.centroid]
  conv_rhs => arg 2; ext z; rw [he z]
  rw [integral_add ha hb,setIntegral_const,integral_const_mul,real_smul,centroid]
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    field_simp
  · simp only [ite_true,map_div₀,conj_ofReal,integral_conj (f := fun z : ℂ => z)]
    field_simp

theorem sum_translations (hn : 2 ≤ n) {u t : Fin k → ℂ}
    (hf : ∀ i z, D.f i z = u i*z + t i) (hu : ∑ i, u i = 0) : ∑ i, t i = 0 := by
  have h := D.sum_centroid hn
  simp_rw [hf] at h
  rwa [Finset.sum_add_distrib,← Finset.sum_mul,hu,zero_mul,zero_add] at h

end Dissection
end Poly
