module
public import Hepta.Track

@[expose] public section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


namespace Track
variable {ρ : ℂ} (h : Compass ρ) (s : Spec)
include h

theorem errA (p : Track) (n : ℕ) (hp : p.lawful) :
    |(ρ^n*p.pos ρ).re*H - (p.read s n).A| ≤ 16 := by
  induction p generalizing n with
  | start j a =>
    have ha : (a:ℝ) ≤ 16 := by exact_mod_cast (show a ≤ 16 from of_decide_eq_true hp)
    have h₁ := mulAbs (abs_of_nonneg (sub_nonneg.mpr ha)).le (h.estimate (n+6*j))
    have h₂ := mulAbs (abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) a)).le (h.estimate (n+(6*j+6)))
    have ht := addAbs h₁ h₂
    rw [pos,read,mul_add,mul_left_comm _ ((16:ℂ)-a),mul_left_comm (ρ^n) (a:ℂ),
      ← pow_add,← pow_add,add_re,mul_re,sub_re,mul_re,sub_im]
    push_cast
    convert ht using 1
    · congr 1
      simp
      ring
    · ring
  | move _ _ _ ih => exact ih _ hp
  | roll f p ih => rw [read,pos,Step.phase_act h]; exact ih _ hp

theorem errB (p : Track) (n : ℕ) :
    |(ρ^n*p.off s ρ).re*H - (p.read s n).B| ≤ (p.read s n).E := by
  induction p generalizing n with
  | start j a => simp [off,read]
  | move i b p ih =>
    have ht := addAbs (ih n)
      (mulAbs (sg_abs b).le (h.poly_bound s.u n (s.line.slot i)))
    simp only [read,off,mul_add,Spec.disp,mul_left_comm (ρ^n) (sg b:ℂ),add_re,
      mul_re (sg b:ℂ),intCast_re,intCast_im,zero_mul,sub_zero]
    push_cast
    convert ht using 1
    · congr 1
      ring
    · ring
  | roll f p ih => rw [read,off,Step.phase_act h]; exact ih _

theorem errC (p : Track) (n : ℕ) (hp : p.lawful) :
    |((ρ^n*p.pos ρ).re - 16*(ρ^3).re)*H - ((p.read s n).A-16*C 3:ℤ)| ≤ 32 := by
  have ht := subAbs (p.errA h s n hp) (mulAbs (abs_of_pos (by norm_num : (0:ℝ)<16)).le
    (h.estimate 3))
  push_cast
  change |(ρ^n*p.pos ρ).re * H - (p.read s n).A - 16*((ρ^3).re*H-C 3)| ≤ _ at ht
  convert ht using 1
  · congr 1
    ring
  · norm_num

end Track

def Spec.unit (s : Spec) : ℤ := (s.line.d:ℤ)*65536

def Spec.side (s : Spec) (i : Fin 5) (n : ℕ) : Bool :=
  decide ((|approx s.u n (s.line.slot i)| - weight (s.line.slot i))*8 > (s.line.d:ℤ)*H)

theorem Fits.limit {ρ : ℂ} {s : Spec} {t : ℝ} {L : Layout 7} (f : Fits s L ρ t)
    {i : Fin 5} {n : ℕ} (hi : s.side i n) : |t*s.unit| ≤ 1048576 := by
  let x := (ρ^n*s.disp ρ i).re
  have he : |x*H-approx s.u n (s.line.slot i)| ≤ (weight (s.line.slot i):ℝ) :=
    f.h.poly_bound _ _ _
  have hd : (s.line.d:ℝ)*(H:ℝ) <
      (|(approx s.u n (s.line.slot i):ℝ)|-weight (s.line.slot i))*8 := by
    exact_mod_cast (show (s.line.d:ℤ)*H < (|approx s.u n (s.line.slot i)|-weight (s.line.slot i))*8
      from of_decide_eq_true hi)
  have h₁ : |(approx s.u n (s.line.slot i):ℝ)| ≤ |x*H|+weight (s.line.slot i) := by
    simpa using subAbs (le_refl |x*H|) he
  rw [abs_mul,abs_of_pos Hpos] at h₁
  have h₂ : (s.line.d:ℝ) ≤ |x| * 8 := by
    apply le_of_mul_le_mul_right _ Hpos
    linarith
  have hx : |x| ≤ ‖s.disp ρ i‖ := by
    exact (abs_re_le_norm _).trans_eq (by rw [Complex.norm_mul,f.h.un,one_mul])
  have hh := f.bounded i
  rw [f.val,Complex.norm_mul,norm_real,Real.norm_eq_abs] at hh
  have ht := mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_right hx
    (by norm_num))) (abs_nonneg t)
  simp [Spec.unit,abs_mul]
  linarith

end Hepta.Q42

