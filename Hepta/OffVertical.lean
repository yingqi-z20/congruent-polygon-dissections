module
public import Hepta.OffLimits

/-! A sharper bound for the imaginary translation. No connectedness of
the sets, and no signed-area or moment computation, is needed. -/

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Model
variable (F : Model L)
open scoped Classical

/-- Reflection in the perpendicular bisector of the two real centers. -/
def cross (z : ℂ) : ℂ := conj (F.back z)

theorem cross_involutive (z : ℂ) : F.cross (F.cross z) = z := by
  simp [cross,back_apply]
  ring

/-- A reversed symmetry of the prototype would be obtained if every point
of the auxiliary copy were paired by this vertical reflection. -/
theorem cross_missing {v : ℂ} (hv : ‖v‖=1) (hg : ∀ z, F.g z=F.g 0+v*z) :
    ∃ z ∈ L.P, F.g.symm (F.cross (F.g z)) ∉ L.P := by
  by_contra! h
  let d : Circle := ⟨v, by
    change v ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,hv]⟩
  let a := -(d⁻¹*d⁻¹)
  let b := v⁻¹*(F.cross (F.g 0)-F.g 0)
  have ht (z : ℂ) : b+(a:ℂ)*conj z = F.g.symm (F.cross (F.g z)) := by
    have hn : v≠0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    apply F.g.injective
    rw [IsometryEquiv.apply_symm_apply,hg,hg z]
    rw [show (a:ℂ)= -(v⁻¹*v⁻¹) by unfold a; rw [Circle.coe_neg,Circle.coe_mul,Circle.coe_inv]]
    simp only [b,cross,back_apply,map_add,map_sub,map_mul,← inv_eq_conj hv]
    field_simp
    ring
  apply L.no_reverse_symmetry a b
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    simpa only [ht] using h w hw
  · intro hz
    refine ⟨_,⟨_,⟨_,h z hz,rfl⟩,rfl⟩,?_⟩
    change b+(a:ℂ)*conj (F.g.symm (F.cross (F.g z))) = z
    rw [ht,IsometryEquiv.apply_symm_apply,F.cross_involutive,IsometryEquiv.symm_apply_apply]

theorem near_im {x : ℂ} (w : Germ L x) (u : Iso) (b : Bool)
    (hu : F.q w u 0 b = true) :
    |(F.site u 0 b x).im - (F.g 0).im| ≤ 1 := by
  simp only [q,present,decide_eq_true_eq] at hu
  have hs := frame_disk (w.weak _ (w.image _ hu (F.perm 0)))
  simp only [IsometryEquiv.trans_apply,F.single] at hs
  have hg : ‖F.site u 0 b x-F.g 0‖ ≤ 1 := by
    rw [← dist_eq_norm,← F.g.symm.dist_eq,IsometryEquiv.symm_apply_apply,dist_zero_right]
    exact hs
  exact (abs_im_le_norm _).trans hg

/-- There is a pair of occupied views at opposite imaginary coordinates.
This also works when the missing-image witness is on an edge. -/
theorem half_height {v : ℂ} (hv : ‖v‖=1) (hg : ∀ z, F.g z=F.g 0+v*z) :
    |(F.g 0).im| ≤ 1 := by
  obtain ⟨z,hz,hn⟩ := F.cross_missing hv hg
  let a := L.f (F.perm 0)
  obtain ⟨w,hp⟩ := Germ.in_part L (F.perm 0) (p:=a z) ⟨z,hz,rfl⟩
  let u := a.symm.trans F.g
  have h₁ : F.q w u 0 false = true := by
    have e : u.trans F.g.symm=a.symm := by ext t : 1; simp [u]
    simp only [q,site_zero,e,present,decide_eq_true_eq]
    exact hp
  have h₂ : F.q w (u.trans F.back) 0 true = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    simp only [q,present,decide_eq_true_eq] at he
    have hh : (F.site (u.trans F.back) 0 true).trans F.g.symm (a z) ∈ L.P :=
      L.shape.closed.mem_of_tendsto
        (((F.site (u.trans F.back) 0 true).trans F.g.symm).continuous.continuousAt.mono_left
          w.near) he
    apply hn
    simpa [u,site_apply,cross] using hh
  have he : F.q w u 0 true = true ∨ F.q w (u.trans F.back) 0 false = true := by
    by_contra! hh
    have he := F.diff_back w u
    rw [diff,diff,h₁,h₂,Bool.eq_false_iff.mpr hh.1,Bool.eq_false_iff.mpr hh.2] at he
    split at he <;> norm_num at he
  have ha := F.near_im w u false h₁
  rw [F.site_zero] at ha
  have hb : |-(u (a z)).im - (F.g 0).im| ≤ 1 := by
    rcases he with h|h
    · simpa [site_apply] using F.near_im w u true h
    · simpa [site_apply,back_apply] using F.near_im w (u.trans F.back) false h
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem tight_y {s : ℕ} {t : Param4} {r : ℝ} (f : Actual s F ρ t r) : |t.y| ≤ 29/50 := by
  have he : F.g 0 = (t.c:ℂ) + t.toParam.p ρ := by rw [f.map,mul_zero,add_zero]
  have hy := F.half_height
    (show ‖ρ^s * Arc.unit ρ r‖=1 by rw [norm_mul,f.h.un,unit_one f.h,one_mul])
    (by intro y; rw [he,f.map])
  rw [he,add_im,ofReal_im,zero_add,Param.p,add_im,ofReal_im,zero_add,mul_im,ofReal_im,
    ofReal_re,zero_mul,add_zero,abs_mul] at hy
  have hh := mul_le_mul_of_nonneg_left (limits f.h).2.2.2 (abs_nonneg t.y)
  unfold vertical at hh
  linarith only [hh,hy]

end Model
end Hepta.Offset


namespace Hepta.Offset

structure Tight (t : Param4) : Prop extends Narrow t where
  vert : |t.y| ≤ 29/50

theorem Model.tight {L : Layout 7} (F : Model L) {s : ℕ} {ρ : ℂ} {t : Param4}
    {r : ℝ} (f : Actual s F ρ t r) : Tight t := ⟨F.narrow f, F.tight_y f⟩

end Hepta.Offset
