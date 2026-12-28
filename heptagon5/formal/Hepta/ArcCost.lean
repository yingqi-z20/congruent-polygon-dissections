module
public import Hepta.ArcDeviation

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


structure Segment where
  l : ℤ
  r : ℤ
  deriving DecidableEq

namespace Segment
def first : Segment := ⟨-90112,90112⟩
def mid (u : Segment) := (u.l+u.r)/2
def left (u : Segment) : Segment := ⟨u.l,u.mid⟩
def right (u : Segment) : Segment := ⟨u.mid,u.r⟩
def contains (u : Segment) (w : ℝ) := eval u.l ≤ w ∧ w ≤ eval u.r

theorem cover {u : Segment} {w : ℝ} (hw : u.contains w) :
    u.left.contains w ∨ u.right.contains w := by
  rcases le_total w (eval u.mid) with hh|hh
  · exact .inl ⟨hw.1,hh⟩
  · exact .inr ⟨hh,hw.2⟩

theorem param {u : Segment} {w : ℝ} (hw : u.contains w) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ w=(1-p)*eval u.l+p*eval u.r := by
  obtain ⟨hl,hr⟩ := hw
  rcases (hl.trans hr).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by simpa using (le_antisymm hl (hr.trans_eq h.symm)).symm⟩
  have hp := sub_pos.mpr h
  refine ⟨(w-eval u.l)/(eval u.r-eval u.l), div_nonneg (sub_nonneg.mpr hl) hp.le,
    (div_le_one hp).mpr (sub_le_sub hr le_rfl),?_⟩
  field_simp
  ring

def extra (u : Segment) : ℤ := 3*(u.r-u.l)^2*H*16
def factor : ℤ := 2*D^2

theorem factor_pos : 0 < (factor:ℝ) := by exact_mod_cast (show 0<factor by decide)

theorem extra_eq (u : Segment) : (u.extra:ℝ) =
    width (eval u.l) (eval u.r)*H*16*factor := by
  simp only [extra,width,eval,factor]
  push_cast
  field_simp [Dpos.ne']

end Segment

def cap (v : Slab) := |v.m|+v.r

theorem cap_ok {v : Slab} {x : ℝ} (hv : v.has x) :
    |x| * scale ≤ (cap v:ℝ) := by
  have hh := abs_sub_abs_le_abs_sub (x*scale) (v.m:ℝ)
  rw [abs_mul,abs_of_pos scale_pos] at hh
  simp only [cap,Int.cast_add,Int.cast_abs]
  unfold Slab.has at hv
  linarith only [hh,hv]

def Load.cost (e : Load) (w : Box) :=
  e.a*scale + |e.c| * cap w.c + |e.p| * (cap w.x+2*cap w.y)

theorem Load.cost_ok (e : Load) {w : Box} {t : Param} (hw : w.has t) :
    e.paid t*scale ≤ (e.cost w:ℝ) := by
  simp only [cost,paid,Int.cast_add,Int.cast_mul,Int.cast_abs,Int.cast_ofNat]
  rw [add_mul,add_mul,mul_assoc _ |t.c|,mul_assoc _ (|t.x|+2*|t.y|),add_mul (|t.x|),mul_assoc 2]
  refine add_le_add (add_le_add le_rfl (mul_le_mul (le_abs_self _) (cap_ok hw.1)
    (mul_nonneg (abs_nonneg _) scale_pos.le) (abs_nonneg _))) ?_
  exact mul_le_mul (le_abs_self _) (add_le_add (cap_ok hw.2.1)
    (mul_le_mul_of_nonneg_left (cap_ok hw.2.2) (by norm_num)))
    (by have := scale_pos; positivity) (abs_nonneg _)

def low (v : Petal.Plane) (w : Box) :=
  (v.a-v.e)*scale + w.c.low v.c + w.x.low v.x + w.y.low v.y

def margin (u : Segment) (e : Load) (t : Param) :=
  width (eval u.l) (eval u.r)*e.paid t*H*16

def enough (u : Segment) (e : Load) (w : Box) (v : Petal.Plane) :=
  decide (u.extra*e.cost w < low v w * Segment.factor)

theorem enough_ok {e : Load} {u : Segment} {v : Petal.Plane} {w : Box} {t : Param}
    {s : ℝ} (ht : v.tracks t s) (hw : w.has t) (h : enough u e w v) :
    margin u e t < s := by
  have he : (u.extra:ℝ)*(e.cost w:ℝ) < (low v w:ℝ)*(Segment.factor:ℝ) :=
    by exact_mod_cast (show u.extra*e.cost w < low v w * Segment.factor from of_decide_eq_true h)
  have hv : (low v w:ℝ) ≤ s * scale := by
    have hs := mul_le_mul_of_nonneg_right (abs_le.mp ht).1 scale_pos.le
    simp only [low,Plane.val,Int.cast_add,Int.cast_sub,Int.cast_mul] at hs ⊢
    linarith only [hs,Slab.estimate hw.1 v.c,Slab.estimate hw.2.1 v.x,Slab.estimate hw.2.2 v.y]
  have hh : 0 ≤ (u.extra:ℝ) := by
    simp only [Segment.extra]
    push_cast
    have := Hpos
    positivity
  have h₁ := (mul_le_mul_of_nonneg_left (e.cost_ok hw) hh).trans_lt he
  have h₂ := h₁.trans_le (mul_le_mul_of_nonneg_right hv Segment.factor_pos.le)
  rw [Segment.extra_eq] at h₂
  apply lt_of_mul_lt_mul_right _ scale_pos.le
  apply lt_of_mul_lt_mul_right _ Segment.factor_pos.le
  unfold margin
  convert h₂ using 1
  ring

end Hepta.Arc

