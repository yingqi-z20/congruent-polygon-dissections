module
public import Hepta.Normalize
public import Hepta.Origin
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Hepta
open Set Complex Function MeasureTheory
open scoped ComplexConjugate ENNReal

variable {Q : Set ℂ}

theorem Region.compact (h : Region Q) : IsCompact Q := by
  obtain ⟨K,hK,hc,rfl⟩ := h
  refine hK.isCompact_sUnion fun C hC => ?_
  obtain ⟨V,hV,rfl⟩ := (hc C hC).finite
  exact hV.isCompact_convexHull ℝ

theorem Region.seams (h : Region Q) : volume (Q \ interior Q) = 0 := by
  obtain ⟨K,hK,hc,rfl⟩ := h
  let := hK.fintype
  refine measure_mono_null (t := ⋃ c : K, frontier c.val) ?_ ?_
  · rintro z ⟨⟨C,hC,hz⟩,hi⟩
    exact mem_iUnion.mpr ⟨⟨C,hC⟩,subset_closure hz,
      fun hint => hi (interior_mono (subset_sUnion_of_mem hC) hint)⟩
  · exact measure_iUnion_null fun c => (hc _ c.property).body.convex.addHaar_frontier _

namespace Layout

theorem plane_volume (g : Iso) : MeasurePreserving g volume volume := by
  have h := (measurePreserving_add_left (volume : Measure ℂ) (g 0)).comp
    g.toRealLinearIsometryEquiv.measurePreserving
  have he : (fun x => g 0 + x) ∘ g.toRealLinearIsometryEquiv = g := by
    ext1 z
    rw [comp_apply,IsometryEquiv.toRealLinearIsometryEquiv_apply,add_sub_cancel]
  rwa [he] at h

theorem turn_integral : (∫ z in frame 7 1, z) = 0 := by
  let r : Circle := ⟨root 7,by
    change root 7 ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,root,cis_norm]⟩
  have hr : r ^ 7 = 1 := by
    ext1
    rw [Circle.coe_pow,Circle.coe_one]
    exact (root_primitive (by decide : 0 < 7)).pow_eq_one
  let g := (rotation r).toIsometryEquiv
  have h := (plane_volume g).setIntegral_image_emb g.toHomeomorph.measurableEmbedding
    (fun z => z) (frame 7 1)
  change (∫ z in turn r (frame 7 1), z) = ∫ z in frame 7 1, (r:ℂ) * z at h
  rw [turn_stable hr,integral_const_mul] at h
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,← h,sub_self] :
    ((r:ℂ)-1)*(∫ z in frame 7 1, z) = 0)).resolve_left
      (sub_ne_zero.mpr ((root_primitive (by decide : 0 < 7)).ne_one (by decide)))

variable (L : Layout 7)

theorem sum_integral : (∑ i, ∫ z in L.P, L.f i z) = 0 := by
  have hd : Pairwise (AEDisjoint volume on L.part) := by
    intro i j hij
    refine measure_mono_null ?_ (measure_union_null (L.region i).seams (L.region j).seams)
    rintro z ⟨hz,hw⟩
    by_cases h : z ∈ interior (L.part i)
    · exact Or.inr ⟨hw,disjoint_left.mp (L.apart hij) h⟩
    · exact Or.inl ⟨hz,h⟩
  have hb : IsCompact (⋃ i, L.part i) := isCompact_iUnion fun i => (L.region i).compact
  have h := integral_iUnion_ae
    (fun i => (L.region i).closed.measurableSet.nullMeasurableSet) hd
    (continuous_id.continuousOn.integrableOn_compact hb)
  change (∫ z in ⋃ i, L.part i, z) = ∑' i, ∫ z in L.part i, z at h
  rw [show (⋃ i, L.part i) = _ from L.cover,turn_integral,tsum_fintype] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
  exact ((plane_volume (L.f i)).setIntegral_image_emb
    (L.f i).toHomeomorph.measurableEmbedding (fun z => z) L.P).symm

def centroid : ℂ := (∫ z in L.P, z) / (volume.real L.P : ℂ)

theorem area_ne : (volume.real L.P : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr ((ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior L.thick).ne'
    L.shape.compact.measure_lt_top.ne).ne')

theorem sum_centroid : ∑ i, L.f i L.centroid = 0 := by
  apply mul_left_cancel₀ L.area_ne
  rw [mul_zero,Finset.mul_sum,← L.sum_integral]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨u,b,he⟩ := iso_form (L.f i)
  have ha : IntegrableOn (fun _ : ℂ => L.f i 0) L.P :=
    continuous_const.continuousOn.integrableOn_compact L.shape.compact
  have hb : IntegrableOn (fun z => (u:ℂ) * if b then conj z else z) L.P := by
    cases b <;> apply ContinuousOn.integrableOn_compact L.shape.compact <;> simp <;> fun_prop
  rw [he L.centroid]
  conv_rhs => arg 2; ext z; rw [he z]
  rw [integral_add ha hb,setIntegral_const,integral_const_mul,real_smul,centroid]
  have h := L.area_ne
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    field_simp
  · simp only [ite_true,map_div₀,conj_ofReal,integral_conj (f := fun z : ℂ => z)]
    field_simp

end Layout
end Hepta

