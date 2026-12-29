module
public import Hepta.MixedBoundary

@[expose] public section
noncomputable section
namespace Hepta.WeightMoment
open Finset Function Gr Rot
open scoped ComplexConjugate

variable {L : Layout 7} {g : Fin 5 → Placement}

theorem summed (hg : L.realizes g) (b : Bool) (φ : Mass →+ ℂ) (j : ℕ)
    (f : Fin 5 → Circle → ℂ) (hf : ∀ i, HasFiniteSupport (f i))
    (he : ∀ i y, f i y = wave j y * φ (X ((g i).vec (b,y)) * packet L (g i) b y)) :
    (∑ i, ∑ᶠ y, f i y) = face φ j := by
  rw [← finsum_sum_comm univ _ (fun i _ => hf i),face]
  refine congrArg finsum (funext fun y => ?_)
  simp only [he,← mul_sum,← map_sum]
  exact congrArg (fun x => wave j y * φ x) (L.equation hg 0 (b,y))

theorem eval_01 (hg : L.realizes g) (b) :
    (∑ i, value (g i) 33 (readAt L (mixed 0) 33) b) = 0 := by
  have he := summed hg b (mixed 0) 33
    (fun i => measureAt L (g i) b (mixed 0) 33 1)
    (fun i => measure_finite _ _ _ _ _) (fun i y => by
      rw [move_01 (packet_zero ..),measureAt,one_mul])
  simp only [read_shift,one_mul,face_zero (by decide : ¬7 ∣ 33)] at he
  exact he

theorem eval_11 (hg : L.realizes g) (b) :
    (∑ i, (value (g i) 34 (readAt L (mixed 1) 34) b +
    swapConj b (g i).t * value (g i) 33 (readAt L (mixed 0) 33) b +
    conj (swapConj b (g i).t) * value (g i) 35 (coeff L 1 35) b)) = 0 := by
  let f (i) := measureAt L (g i) b (mixed 1) 34 1
  let r (i) := measureAt L (g i) b (mixed 0) 33 (swapConj b (g i).t)
  let q (i) := measureAt L (g i) b (M 1) 35 (conj (swapConj b (g i).t))
  have hf (i) : HasFiniteSupport (f i) := measure_finite ..
  have hr (i) : HasFiniteSupport (r i) := measure_finite ..
  have hq (i) : HasFiniteSupport (q i) := measure_finite ..
  have he := summed hg b (mixed 1) 34 (fun i y => f i y + r i y + q i y)
    (fun i => ((hf i).fun_add (hr i)).fun_add (hq i)) (fun i y => by
      rw [move_11 (packet_zero ..)]
      have ht : (g i).vec (b,y) = (y:ℂ)*swapConj b (g i).t := rfl
      simp only [f,r,q,measureAt,wave,ht,map_mul,
        ← Complex.inv_eq_conj (Circle.norm_coe y),show 35=34+1 from rfl,show 34=33+1 from rfl,pow_succ]
      have hn := Circle.coe_ne_zero y
      field_simp)
  simp only [finsum_add_distrib ((hf _).fun_add (hr _)) (hq _),
    finsum_add_distrib (hf _) (hr _),face_zero (by decide : ¬7 ∣ 34)] at he
  simp only [f,r,q,read_shift,one_mul] at he
  exact he

theorem eval_21 (hg : L.realizes g) (b) :
    (∑ i, (value (g i) 35 (readAt L (mixed 2) 35) b +
    (2 * swapConj b (g i).t) * value (g i) 34 (readAt L (mixed 1) 34) b +
    (swapConj b (g i).t)^2 * value (g i) 33 (readAt L (mixed 0) 33) b +
    conj (swapConj b (g i).t) * value (g i) 36 (coeff L 2 36) b +
    (2 * swapConj b (g i).t * conj (swapConj b (g i).t)) *
      value (g i) 35 (coeff L 1 35) b)) = face (mixed 2) 35 := by
  let f (i) := measureAt L (g i) b (mixed 2) 35 1
  let r (i) := measureAt L (g i) b (mixed 1) 34 (2 * swapConj b (g i).t)
  let q (i) := measureAt L (g i) b (mixed 0) 33 ((swapConj b (g i).t)^2)
  let a (i) := measureAt L (g i) b (M 2) 36 (conj (swapConj b (g i).t))
  let v (i) := measureAt L (g i) b (M 1) 35
    (2 * swapConj b (g i).t * conj (swapConj b (g i).t))
  have hf (i) : HasFiniteSupport (f i) := measure_finite ..
  have hr (i) : HasFiniteSupport (r i) := measure_finite ..
  have hq (i) : HasFiniteSupport (q i) := measure_finite ..
  have ha (i) : HasFiniteSupport (a i) := measure_finite ..
  have hv (i) : HasFiniteSupport (v i) := measure_finite ..
  have hh (i) := ((hf i).fun_add (hr i)).fun_add (hq i)
  have he := summed hg b (mixed 2) 35 (fun i y => f i y + r i y + q i y + a i y + v i y)
    (fun i => ((hh i).fun_add (ha i)).fun_add (hv i)) (fun i y => by
      rw [move_21 (packet_zero ..)]
      have ht : (g i).vec (b,y) = (y:ℂ)*swapConj b (g i).t := rfl
      simp only [f,r,q,a,v,measureAt,wave,ht,map_mul,
        ← Complex.inv_eq_conj (Circle.norm_coe y),show 36=35+1 from rfl,show 35=34+1 from rfl,
        show 34=33+1 from rfl,pow_succ]
      have hn := Circle.coe_ne_zero y
      field_simp)
  simp only [finsum_add_distrib ((hh _).fun_add (ha _)) (hv _),
    finsum_add_distrib (hh _) (ha _),finsum_add_distrib ((hf _).fun_add (hr _)) (hq _),
    finsum_add_distrib (hf _) (hr _)] at he
  simp only [f,r,q,a,v,read_shift,one_mul] at he
  exact he
end Hepta.WeightMoment

