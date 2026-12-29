module
public import Hepta.ThirdEdge

@[expose] public section
noncomputable section
namespace Hepta.Layout
open Set Complex Function MeasureTheory Rot
open scoped ComplexConjugate

theorem turn_sq : (∫ z in frame 7 1, z^2) = 0 := by
  let g := (rotation r).toIsometryEquiv
  have h := (plane_volume g).setIntegral_image_emb g.toHomeomorph.measurableEmbedding
    (fun z => z^2) (frame 7 1)
  change (∫ z in turn r (frame 7 1), z^2) = ∫ z in frame 7 1, ((r:ℂ)*z)^2 at h
  simp_rw [turn_stable r_seven,mul_pow,integral_const_mul] at h
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,← h,sub_self] :
    ((r:ℂ)^2-1)*(∫ z in frame 7 1, z^2) = 0)).resolve_left r_sq_ne

variable (L : Layout 7)

theorem sum_sq_integral : (∑ i, ∫ z in L.P, (L.f i z)^2) = 0 := by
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
    ((show Continuous (fun z : ℂ => z^2) by fun_prop).continuousOn.integrableOn_compact hb)
  change (∫ z in ⋃ i, L.part i, z^2) = ∑' i, ∫ z in L.part i, z^2 at h
  rw [show (⋃ i, L.part i) = _ from L.cover,turn_sq,tsum_fintype] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
  exact ((plane_volume (L.f i)).setIntegral_image_emb
    (L.f i).toHomeomorph.measurableEmbedding (fun z => z^2) L.P).symm

def avg (k : ℕ) (b : Bool) : ℂ := (∫ z in L.P, swapConj b z ^ k) / (volume.real L.P:ℂ)

theorem sum_views (b : Bool) (k : ℕ)
    (h : (∑ i, ∫ z in L.P, (L.f i z)^k) = 0) :
    (∑ i, ∫ z in L.P, (swapConj b (L.f i z))^k) = 0 := by
  cases b
  · exact h
  · simpa only [map_sum,map_zero,swapConj_true,← integral_conj,map_pow] using congrArg (conj : ℂ →+* ℂ) h

end Hepta.Layout

namespace Hepta.WeightMoment
open Set Complex Function MeasureTheory Finset
open scoped ComplexConjugate

variable {L : Layout 7} {g : Fin 5 → Placement}

theorem entered (a : Placement) (b : Bool) (z : ℂ) :
    swapConj b (a.atPt z) = swapConj b a.t + alpha a b * swapConj (b ^^ a.rev) z := by
  cases b <;> cases hr : a.rev <;> simp [Placement.atPt,alpha,hr]

theorem area_second (he : ∀ i z, (g i).atPt z = L.f i z) : Second g 0 := by
  have hn := L.area_ne
  have hi (t u : ℂ) (r : Bool) (k : ℕ) :
      IntegrableOn (fun z => t * (swapConj r z)^k + u) L.P := by
    apply ContinuousOn.integrableOn_compact L.shape.compact
    cases r <;> simp only [swapConj_true,swapConj_false] <;> fun_prop
  have ha (t : ℂ) (r : Bool) (k : ℕ) :
      IntegrableOn (fun z => t * (swapConj r z)^k) L.P := by simpa using hi t 0 r k
  refine ⟨fun _ => 1/5,fun b => L.avg 1 b / 5,fun b => L.avg 2 b / 10,?_,?_,?_⟩
  · intro b
    norm_num [value]
  · intro b
    have h := L.sum_views b 1 (by simpa using L.sum_integral)
    apply Eq.trans _ (show (∑ i, ∫ z in L.P, swapConj b (L.f i z)^1)/(5*(volume.real L.P:ℂ)) = 0 by
      rw [h,zero_div])
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [← he,entered,pow_one]
    have hc : IntegrableOn (fun _ : ℂ => swapConj b (g i).t) L.P :=
      continuous_const.continuousOn.integrableOn_compact L.shape.compact
    have ht := ha (alpha (g i) b) (b ^^ (g i).rev) 1
    simp only [pow_one] at ht
    rw [integral_add hc ht,setIntegral_const,integral_const_mul,real_smul]
    simp only [value,Layout.avg,pow_zero,pow_one]
    field_simp
    ring
  · intro b
    have h := L.sum_views b 2 L.sum_sq_integral
    apply Eq.trans _ (show (∑ i, ∫ z in L.P, swapConj b (L.f i z)^2)/(10*(volume.real L.P:ℂ)) = 0 by
      rw [h,zero_div])
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    let t := swapConj b (g i).t
    let a := alpha (g i) b
    let r := b ^^ (g i).rev
    have hs (z : ℂ) : swapConj b (L.f i z)^2 =
        (2*t*a * swapConj r z ^ 1 + t^2) + a^2 * swapConj r z ^ 2 := by
      rw [← he,entered]
      unfold t a r
      ring
    simp_rw [hs]
    have hc : IntegrableOn (fun _ : ℂ => t^2) L.P :=
      continuous_const.continuousOn.integrableOn_compact L.shape.compact
    rw [integral_add (hi _ _ _ _) (ha _ _ _),integral_add (ha _ _ _) hc,
        setIntegral_const,integral_const_mul,integral_const_mul,real_smul]
    simp only [value,t,a,r,Layout.avg,pow_one,pow_zero]
    field_simp
    ring

end Hepta.WeightMoment

