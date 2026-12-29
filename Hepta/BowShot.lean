module
public import Hepta.BowError

@[expose] public section
noncomputable section
namespace Hepta.Bow
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix


theorem slack_ok (r : ℤ) : 27+63000000*argAt r≤(slack r:ℝ) := by
  have hd : 0<Dial.scale := by decide
  have ht : (63000000:ℝ)*r< (↑(63000000*r/Dial.scale:ℤ)+1)*(Dial.scale:ℝ) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self (63000000*r) hd
  rw [argAt,← mul_div_assoc]
  have hu := (div_lt_iff₀ scale_pos).mpr ht
  simp only [slack,Int.cast_add,Int.cast_ofNat]
  linarith

theorem beam_err {a : Angles} {w : Box} (h : w.Has a) (p : Form) {v : ℂ} (hv : ‖v‖≤2) :
    10000000*(ray (argAt (p.center w))*v).re ≤
    10000000*(ray (p.eval a)*v).re+slack (p.radius w)-27 := by
  have he := p.enclose h
  have h₁ := angle_error (argAt (p.center w)) (p.eval a)
  rw [abs_sub_comm] at h₁
  have h₂ := h₁.trans (mul_le_mul he Real.pi_lt_d2.le Real.pi_pos.le ((abs_nonneg _).trans he))
  have h₃ := re_le_norm ((ray (argAt (p.center w))-ray (p.eval a))*v)
  rw [norm_mul] at h₃
  have h₄ := h₃.trans (mul_le_mul h₂ hv (norm_nonneg _) ((norm_nonneg _).trans h₂))
  rw [sub_mul,sub_re] at h₄
  linarith only [h₄,slack_ok (p.radius w)]

theorem Shot.sound {a : Angles} {u : Point} {w : Box} {s : Shot} (h : w.Has a)
    (hs : s.holds a u) : (s.plane w).holds u := by
  obtain ⟨hv,hh⟩ := hs
  have he := beam_err h s.angle hv
  rw [mul_add,add_re,← ray_add,ray_real] at he
  have ht := cos_error (s.angle.center w+fixed s.v)
  rw [arg_add,loc] at ht
  have ha := (s.k.base s.normal).add_val (s.k.shift (s.angle.center w)) u
  have hb := base_err s.k s.normal u
  have hc := shift_err s.k (s.angle.center w) u
  let i := s.angle.center w
  change ((s.k.base s.normal).add (s.k.shift i)).val u ≤
    ((↑(s.k.cap + slack (s.angle.radius w)-Dial.cos (i+fixed s.v)):ℝ))
  dsimp only [i]
  rw [ha,Int.cast_sub,Int.cast_add]
  linarith only [hh,hb,hc,cap_ok s.k,he,(abs_le.mp ht).1]

end Hepta.Bow

