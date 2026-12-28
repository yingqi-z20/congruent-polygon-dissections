module
public import Hepta.OffCrate

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}

def Weight.cost (e : Weight) (w : Crate) :=
  e.a*scale + |e.c| * cap w.c + |e.p| * (cap w.x+2*cap w.y) + |e.e| * cap w.e

theorem Weight.cost_ok (e : Weight) {w : Crate} {t : Param4} (hw : w.has t) :
    e.paid t*scale ≤ (e.cost w:ℝ) := by
  have he := Arc.Load.cost_ok ⟨e.a,e.c,e.p⟩ (w:=⟨w.c,w.x,w.y⟩)
    (t:=t.toParam) ⟨hw.1,hw.2.1,hw.2.2.1⟩
  rw [paid,add_mul,cost,Int.cast_add,Int.cast_mul,Int.cast_abs,mul_assoc (e.e:ℝ)]
  exact add_le_add he (mul_le_mul (le_abs_self _) (cap_ok hw.2.2.2)
    (mul_nonneg (abs_nonneg _) scale_pos.le) (abs_nonneg _))

def lower (v : Form) (w : Crate) :=
  (v.a-v.err)*scale + w.c.low v.c + w.x.low v.x + w.y.low v.y + w.e.low v.e

def fee (u : Segment) (e : Weight) (t : Param4) :=
  width (eval u.l) (eval u.r)*e.paid t*H*4096

def sufficient (u : Segment) (e : Weight) (w : Crate) (v : Form) :=
  decide (u.extra*256*e.cost w < lower v w * Segment.factor)

theorem sufficient_ok {e : Weight} {u : Segment} {v : Form} {w : Crate} {t : Param4}
    {s : ℝ} (ht : v.tracks t s) (hw : w.has t) (h : sufficient u e w v) :
    fee u e t < s := by
  have he : (u.extra:ℝ)*256*(e.cost w:ℝ) < (lower v w:ℝ)*(Segment.factor:ℝ) :=
    by exact_mod_cast (show u.extra*256*e.cost w < lower v w * Segment.factor from of_decide_eq_true h)
  have hv : (lower v w:ℝ) ≤ s * scale := by
    have hs := mul_le_mul_of_nonneg_right (abs_le.mp ht).1 scale_pos.le
    simp only [lower,Form.val,Int.cast_add,Int.cast_sub,Int.cast_mul] at hs ⊢
    linarith only [hs,Slab.estimate hw.1 v.c,Slab.estimate hw.2.1 v.x,Slab.estimate hw.2.2.1 v.y,Slab.estimate hw.2.2.2 v.e]
  have hh : 0 ≤ (u.extra:ℝ)*256 := by
    simp only [Segment.extra]
    push_cast
    have := Hpos
    positivity
  have h₁ := (mul_le_mul_of_nonneg_left (e.cost_ok hw) hh).trans_lt he
  have h₂ := h₁.trans_le (mul_le_mul_of_nonneg_right hv Segment.factor_pos.le)
  rw [Segment.extra_eq] at h₂
  apply lt_of_mul_lt_mul_right _ scale_pos.le
  apply lt_of_mul_lt_mul_right _ Segment.factor_pos.le
  unfold fee
  convert h₂ using 1
  ring

end Hepta.Offset


