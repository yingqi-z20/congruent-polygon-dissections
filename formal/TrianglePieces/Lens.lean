module

public import TrianglePieces.Centers

@[expose] public section

/-! Geometry of the lens cut out by two different unit disks. A point
on one circle strictly inside the other sees the common chord under an
obtuse angle. The two minor arcs are on opposite sides of the chord. -/
noncomputable section
namespace Poly.Pieces
open Set Complex Hepta HalfOdd Winding
open scoped Real Classical
variable {a b c d p q u w : ℂ}

theorem ang_triangle (hp : p ≠ u) (hw : w ≠ u) (hq : q ≠ u) :
    ang u p q ≤ ang u p w + ang u w q := by
  by_cases ht : π ≤ ang u p w + ang u w q
  · exact (abs_arg_le_pi _).trans ht
  unfold ang at *
  let r := (w-u)/(p-u)
  let s := (q-u)/(w-u)
  have hr : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr hw) (sub_ne_zero.mpr hp)
  have hs : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hq) (sub_ne_zero.mpr hw)
  have h := (abs_add_le r.arg s.arg).trans_lt (lt_of_not_ge ht)
  have hh : r * s = (q-u)/(p-u) := by
    rw [mul_comm]
    exact div_mul_div_cancel₀ (sub_ne_zero.mpr hw)
  rw [← hh,arg_mul hr hs ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩]
  exact abs_add_le _ _

def dot (z w : ℂ) := z.re*w.re + z.im*w.im

private theorem len (a b : ℂ) : dist a b ^ 2 = (a.re-b.re)^2 + (a.im-b.im)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,normSq_apply,sub_re,sub_im]
  ring

theorem obtuse (hp : p ≠ u) (h : dot (u-p) (q-u) > 0) : π/2 < ang u p q := by
  rw [ang,← not_le,abs_arg_le_pi_div_two_iff,not_le,div_re,← add_div]
  apply div_neg_of_neg_of_pos _ (normSq_pos.mpr (sub_ne_zero.mpr hp))
  simp only [dot,sub_re,sub_im] at h ⊢
  linarith

/-- u is on the circle about d, strictly inside the circle about c. -/
structure Arc (c d p q u : ℂ) : Prop where
  cd : c ≠ d
  pq : p ≠ q
  pc : dist p c = 1
  pd : dist p d = 1
  qc : dist q c = 1
  qd : dist q d = 1
  uc : dist u c < 1
  ud : dist u d = 1

namespace Arc
variable (h : Arc c d p q u)
include h

theorem pu : p ≠ u := by
  rintro rfl
  exact h.uc.ne h.pc

theorem qu : q ≠ u := by
  rintro rfl
  exact h.uc.ne h.qc

theorem swap : Arc c d q p u :=
  ⟨h.cd,h.pq.symm,h.qc,h.qd,h.pc,h.pd,h.uc,h.ud⟩

theorem middle : p+q = c+d := chord_sum h.cd h.pq h.pc h.qc h.pd h.qd

theorem acute_projection : 0 < dot (u-p) (q-u) := by
  have hu := pow_lt_pow_left₀ h.uc dist_nonneg (by decide : (2:ℕ) ≠ 0)
  have hd := congrArg (fun z : ℝ => z^2) h.ud
  have hp := congrArg (fun z : ℝ => z^2) h.pc
  have hp' := congrArg (fun z : ℝ => z^2) h.pd
  have eq : q = c+d-p := by linear_combination h.middle
  simp only [eq,dot,sub_re,sub_im,add_re,add_im,len] at hu hd hp hp' ⊢
  linarith

theorem wide : π/2 < ang u p q := obtuse h.pu h.acute_projection

theorem along : 0 < dot (q-p) (u-p) := by
  have ht := h.acute_projection
  simp only [dot,sub_re,sub_im] at ht ⊢
  linarith [sq_nonneg (u.re-p.re),sq_nonneg (u.im-p.im)]

theorem across : 0 < dot (u-p) (c-d) := by
  have hu := pow_lt_pow_left₀ h.uc dist_nonneg (by decide : (2:ℕ) ≠ 0)
  have hd := congrArg (fun z : ℝ => z^2) h.ud
  have hp := congrArg (fun z : ℝ => z^2) h.pc
  have hp' := congrArg (fun z : ℝ => z^2) h.pd
  simp only [dot,sub_re,sub_im,len] at hu hd hp hp' ⊢
  linarith

theorem normal : dot (q-p) (c-d) = 0 := by
  have hp := congrArg (fun z : ℝ => z^2) h.pc
  have hp' := congrArg (fun z : ℝ => z^2) h.pd
  have hq := congrArg (fun z : ℝ => z^2) h.qc
  have hq' := congrArg (fun z : ℝ => z^2) h.qd
  simp only [dot,sub_re,sub_im,len] at hp hp' hq hq' ⊢
  linarith

/-- The linear functional vanishing on the ray pu takes strictly
positive values at q and on the other arc. -/
def sep (p q c d u : ℂ) (x : ℂ) : ℝ :=
  dot (x-p) (q-p) * dot (u-p) (c-d) - dot (x-p) (c-d) * dot (u-p) (q-p)

theorem sep_q : 0 < sep p q c d u q := by
  rw [sep,h.normal,zero_mul,sub_zero]
  apply mul_pos _ h.across
  exact normSq_pos.mpr (sub_ne_zero.mpr h.pq.symm)

theorem sep_w (hw : Arc d c p q w) : 0 < sep p q c d u w := by
  have hw' : dot (w-p) (c-d) < 0 := by
    have ht := hw.across
    simp only [dot,sub_re,sub_im] at ht ⊢
    linarith
  have hp : 0 < dot (w-p) (q-p) := by simpa only [dot,mul_comm] using hw.along
  have hu : 0 < dot (u-p) (q-p) := by simpa only [dot,mul_comm] using h.along
  exact sub_pos.mpr ((mul_neg_of_neg_of_pos hw' hu).trans (mul_pos hp h.across))

omit h in
private theorem sep_det (p q c d u x : ℂ) :
    sep p q c d u x = -det (q-p) (c-d) * det (u-p) (x-p) := by
  unfold sep dot det
  ring

theorem same_side (hw : Arc d c p q w) :
    0 < ((q-p)/(u-p)).im * ((w-p)/(u-p)).im := by
  have he := mul_pos h.sep_q (h.sep_w hw)
  rw [sep_det,sep_det] at he
  have he' : 0 < det (u-p) (q-p) * det (u-p) (w-p) := by
    apply pos_of_mul_pos_right (a := (-det (q-p) (c-d))^2) _ (sq_nonneg _)
    convert he using 1
    ring
  rw [div_im,div_im,← sub_div,← sub_div,div_mul_div_comm]
  apply div_pos _ (mul_pos (normSq_pos.mpr (sub_ne_zero.mpr h.pu.symm))
    (normSq_pos.mpr (sub_ne_zero.mpr h.pu.symm)))
  convert he' using 1
  unfold det
  ring

end Arc

/-- Interior disjointness precludes two triangles based on the same
edge and lying on the same side. Only one side probe is needed. -/
theorem overlap {X Y : Set ℂ} (hx : Body X) (hy : Body Y)
    (hp : p ∈ X) (hu : u ∈ X) (hq : q ∈ X) (hp' : p ∈ Y) (hu' : u ∈ Y) (hw : w ∈ Y)
    (hs : 0 < ((q-p)/(u-p)).im * ((w-p)/(u-p)).im) :
    ¬ Disjoint (interior X) (interior Y) := by
  have ray {Z : Set ℂ} (h₁ : p ∈ Z) (h₂ : u ∈ Z) : Ray Z p (u-p) :=
    ⟨h₁,1,one_pos,by simpa⟩
  have h₁ := sector_inside hx (ray hp hu) (show Side X p (u-p) (w-p) from ⟨q,hq,hs⟩)
  have h₂ := sector_inside hy (ray hp' hu') (show Side Y p (u-p) (w-p) from
    ⟨w,hw,mul_self_pos.mpr (right_ne_zero_of_mul hs.ne')⟩)
  obtain ⟨z,hz,hz'⟩ := (h₁.and h₂).exists
  exact fun h => disjoint_left.mp h hz hz'

end Poly.Pieces
