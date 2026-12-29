module
public import Hepta.OffSize

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

/-- Coordinates adapted to the reflection and the real translation. -/
structure Narrow (t : Param4) : Prop where
  c : |t.c|≤1
  x : |t.x|≤3/2
  y : |t.y|≤29/25
  e : |t.e|≤1
  sub : |t.c-t.e|≤1
  add : |t.c+t.e|≤29/25
  shift : |t.x-t.e/2|≤1

namespace Model
variable (F : Model L) {x : ℂ} (w : Germ L x)
open scoped Classical

theorem diff_near (u : Iso) (h : F.diff w u 0 ≠ 0) :
    |(u x).re - (F.g 0).re| ≤ 1 := by
  obtain ⟨b,hb⟩ : ∃ b, F.q w u 0 b=true := by
    by_contra! hn
    rw [diff,Bool.eq_false_iff.mpr (hn false),Bool.eq_false_iff.mpr (hn true)] at h
    exact h (sub_self _)
  simp only [q,present,decide_eq_true_eq] at hb
  have hs := frame_disk (w.weak _ (w.image _ hb (F.perm 0)))
  simp only [IsometryEquiv.trans_apply,F.single] at hs
  have hg : ‖F.site u 0 b x-F.g 0‖ ≤ 1 := by
    rw [← dist_eq_norm,← F.g.symm.dist_eq,IsometryEquiv.symm_apply_apply,dist_zero_right]
    exact hs
  have hr := (abs_re_le_norm _).trans hg
  cases b <;> simpa [site_apply] using hr

theorem close_re (u : Iso) (h : F.diff w u 0 ≠ 0) :
    |(F.g 0).re - F.c - F.e/2| ≤ 1 := by
  have hn : F.diff w (u.trans F.back) 0≠0 := by
    rw [F.diff_back]; exact mul_ne_zero (by split <;> decide) h
  have hf := F.diff_near w (u.trans F.back) hn
  rw [IsometryEquiv.trans_apply,F.back_apply,sub_re,add_re,sub_re,ofReal_re,ofReal_re] at hf
  rw [abs_le] at hf ⊢
  obtain ⟨a,b⟩ := abs_le.mp (F.diff_near w u h)
  constructor <;> linarith

theorem close_norm (u : Iso) (h : F.diff w u 0 ≠ 0) :
    ‖F.g 0-F.c‖ ≤ 2 := by
  obtain ⟨b,hb⟩ : ∃ b, F.q w u 0 b=true := by
    by_contra! hn
    rw [diff,Bool.eq_false_iff.mpr (hn false),Bool.eq_false_iff.mpr (hn true)] at h
    exact h (sub_self _)
  simp only [q,present,decide_eq_true_eq] at hb
  have hs := frame_disk (w.weak _ (w.image _ hb (F.perm 0)))
  simp only [IsometryEquiv.trans_apply,F.single] at hs
  have hg : dist (F.g 0) (F.site u 0 b x) ≤ 1 := by
    rw [← F.g.symm.dist_eq,IsometryEquiv.symm_apply_apply,dist_zero_left]
    exact hs
  have hr := F.radius (F.diff_room w u h)
  have hm : ‖u x-F.c‖ ≤ 1 := by nlinarith [sq_nonneg F.c]
  have hj : dist (F.site u 0 b x) F.c ≤ 1 := by
    rw [dist_eq_norm,site_apply,pow_zero,one_mul,add_sub_cancel]
    cases b
    · exact hm
    rw [swapConj_true,← conj_ofReal F.c,←map_sub,norm_conj]
    exact hm
  rw [←dist_eq_norm]
  exact (dist_triangle _ _ _).trans ((add_le_add hg hj).trans (by norm_num))

theorem narrow {s : ℕ} {t : Param4} {r : ℝ} (f : Actual s F ρ t r) : Narrow t := by
  have he : F.g 0 = (t.c:ℂ) + t.toParam.p ρ := by rw [f.map,mul_zero,add_zero]
  obtain ⟨z,v,u,hu⟩ := F.witness
    (show ‖ρ^s * Arc.unit ρ r‖=1 by rw [norm_mul,f.h.un,unit_one f.h,one_mul])
    (by intro y; rw [he,f.map])
  obtain ⟨j,_,_,hj⟩ := F.supported v u (by decide) hu
  obtain ⟨hc,hb,hm,ha⟩ := F.axes (F.center_room hj)
  have ht := F.close_re v u hu
  have hp := F.close_norm v u hu
  rw [f.c,f.e] at hm ha
  rw [f.c] at hc
  rw [f.e] at hb
  rw [he,f.c,f.e,add_re,ofReal_re,Param.p,add_re,ofReal_re,mul_re,ofReal_re,
    ofReal_im,show (ρ^7-ρ^35).re=0 from Axis.re f.h] at ht
  have hx : |t.x-t.e/2| ≤ 1 := by convert ht using 2;ring
  rw [he,f.c,add_sub_cancel_left] at hp
  have hy := (abs_im_le_norm _).trans hp
  rw [Param.p,add_im,ofReal_im,zero_add,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,abs_mul] at hy
  refine ⟨hc,?_,?_,hb,hm,ha,hx⟩
  · rw [abs_le] at hb hx ⊢
    constructor <;> linarith
  · have he := mul_le_mul_of_nonneg_left (limits f.h).2.2.2 (abs_nonneg t.y)
    unfold vertical at he
    linarith only [he,hy]

end Model
end Hepta.Offset

