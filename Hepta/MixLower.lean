module
public import Hepta.MixConst

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem sine_det (a b x y : ℝ) :
    Real.sin (a-x)*Real.sin (b-y)-Real.sin (a-y)*Real.sin (b-x) =
    Real.sin (b-a)*Real.sin (y-x) := by
  simp only [Real.sin_sub]
  ring

theorem sin_turn {s : ℝ} (hs : 0<s) (hu : s<1) : 0<Real.sin (s*pi) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left Real.pi_pos hu)

theorem sine_shift {z t u : ℝ} (ht : 0<t) (hs : t≤u) (hu : u<2/7)
    (h : Real.sin ((1/7-t)*pi)≤z*Real.sin ((2/7-t)*pi)) :
    Real.sin ((1/7-u)*pi)≤z*Real.sin ((2/7-u)*pi) := by
  rcases hs.eq_or_lt with rfl|hl
  · exact h
  have h₁ := sin_turn (s:=1/7) (by norm_num) (by norm_num)
  have h₂ := sin_turn (s:=u-t) (by linarith) (by linarith)
  have h₃ := sin_turn (s:=2/7-t) (by linarith) (by linarith)
  have h₄ := sin_turn (s:=2/7-u) (by linarith) (by linarith)
  have he := sine_det (1/7*pi) (2/7*pi) (t*pi) (u*pi)
  rw [show 2/7*pi-1/7*pi=1/7*pi by ring] at he
  simp only [← sub_mul] at he
  apply le_of_mul_le_mul_right _ h₃
  linarith only [mul_pos h₁ h₂,he,mul_le_mul_of_nonneg_right h h₄.le]

end Hepta.Mix

namespace Hepta.Mirror.Hub
open Mix Gap
open Real (pi)
variable (M : Hub)

theorem lower_bound (hc : M.c<0) {B : ℕ} (hb : B<64) (hn : ¬ M.E 64 B) :
    Real.sin ((1/7-B/224)*pi)≤-M.c*Real.sin ((2/7-B/224)*pi) := by
  obtain ⟨w,t,ht,hu,he⟩ := M.backward hc hn
  have hs : (B:ℝ)/224<2/7 := by linarith [show (B:ℝ)<64 by exact_mod_cast hb]
  apply sine_shift ht hu.le hs
  apply back_sine ht (by linarith)
  have h := M.hit w M.atRoot (tick (-t)) (by omega)
  rw [M.atRoot_apply] at h
  rwa [Complex.ofReal_neg,neg_neg,← sub_eq_add_neg]

theorem low20 (hc : M.c<0) (hn : ¬ M.E 64 20) : 28/100 < -M.c := by
  have h := M.lower_bound hc (by decide) hn
  rw [Nat.cast_ofNat] at h
  linarith only [h,sn20.1,mul_le_mul_of_nonneg_left sd20.2 (neg_nonneg.mpr hc.le)]

theorem low14 (hc : M.c<0) (hn : ¬ M.E 64 14) : 38/100 < -M.c := by
  have h := M.lower_bound hc (by decide) hn
  rw [Nat.cast_ofNat] at h
  linarith only [h,sn14.1,mul_le_mul_of_nonneg_left sd14.2 (neg_nonneg.mpr hc.le)]

theorem low7 (hc : M.c<0) (hn : ¬ M.E 64 7) : 475/1000 < -M.c := by
  have h := M.lower_bound hc (by decide) hn
  rw [Nat.cast_ofNat] at h
  linarith only [h,sn7.1,mul_le_mul_of_nonneg_left sd7.2 (neg_nonneg.mpr hc.le)]

end Hepta.Mirror.Hub

