module
public import Hepta.ArcSecant

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


def D : ℤ := 4096000
def eval (x : ℤ) : ℝ := x / (D:ℝ)

theorem Dpos : (0:ℝ) < D := by norm_num [D]

/-- Exact arithmetic in ℚ(√-3). Only the final projection is rounded. -/
structure Ratio where
  a : ℤ
  b : ℤ
  d : ℤ

namespace Ratio

def start (x : ℤ) : Ratio := ⟨D*D-3*x*x,2*x*D,D*D+3*x*x⟩
def mul (p q : Ratio) : Ratio :=
  ⟨p.a*q.a-3*p.b*q.b,p.a*q.b+p.b*q.a,p.d*q.d⟩
def flip (p : Ratio) : Ratio := ⟨p.a,-p.b,p.d⟩
def power (x : ℤ) : ℕ → Ratio
  | 0 => ⟨1,0,1⟩
  | n+1 => (power x n).mul (start x)

def use (x : ℤ) : ℤ → Ratio
  | .ofNat n => power x n
  | .negSucc n => (power x (n+1)).flip

def Has (p : Ratio) (ρ z : ℂ) : Prop :=
  0 < p.d ∧ z * p.d = p.a + (p.b:ℂ) * vertical ρ

variable (h : Compass ρ)
include h

theorem begin_ok (x : ℤ) : (start x).Has ρ (unit ρ (eval x)) := by
  constructor
  · have hd : 0 < D := by decide
    simp only [start]
    nlinarith [sq_nonneg x]
  · rw [unit,div_mul_eq_mul_div,div_eq_iff (den_ne h _)]
    simp only [start,den,eval]
    push_cast
    have hd : (D:ℂ) ≠ 0 := by exact_mod_cast (show D≠0 by decide)
    field_simp
    linear_combination 2*(x:ℂ)^2*D*axisSq h

variable {p q : Ratio} {z w : ℂ}

theorem Has.mul (hp : p.Has ρ z) (hq : q.Has ρ w) : (p.mul q).Has ρ (z*w) := by
  refine ⟨mul_pos hp.1 hq.1,?_⟩
  unfold Ratio.mul
  push_cast
  rw [show z*w*(p.d*q.d:ℂ) = (z*p.d)*(w*q.d) by ring,hp.2,hq.2]
  linear_combination (p.b:ℂ)*q.b*axisSq h

theorem Has.flip (hp : p.Has ρ z) : p.flip.Has ρ (conj z) := by
  refine ⟨hp.1,?_⟩
  have he := congrArg conj hp.2
  simpa [Ratio.flip,flipAxis ρ h] using he

theorem power_ok (x : ℤ) (n : ℕ) : (power x n).Has ρ (unit ρ (eval x)^n) := by
  induction n with
  | zero => simp [power,Has]
  | succ n ih => rw [power,pow_succ];exact Has.mul h ih (begin_ok h x)

theorem use_ok (x j : ℤ) : (use x j).Has ρ (unit ρ (eval x)^j) := by
  cases j with
  | ofNat n => simpa [use] using power_ok h x n
  | negSucc n =>
    rw [use,zpow_negSucc,inv_eq_conj (by rw [norm_pow,unit_one h,one_pow])]
    exact Has.flip h (power_ok h x (n+1))

theorem bounds (hp : p.Has ρ z) (hz : ‖z‖ = 1) : |(p.a:ℝ)| ≤ p.d ∧ |(p.b:ℝ)| ≤ p.d := by
  have hn : ‖z*p.d‖ = (p.d:ℝ) := by
    rw [norm_mul,hz,one_mul,Complex.norm_intCast,abs_of_pos (by exact_mod_cast hp.1)]
  have ha := (abs_re_le_norm _).trans_eq hn
  have hb := (abs_im_le_norm _).trans_eq hn
  rw [hp.2] at ha hb
  simp only [add_re,add_im,mul_re,mul_im,intCast_re,intCast_im,Axis.re h,mul_zero,
    zero_mul,add_zero,sub_zero,zero_add,abs_mul] at ha hb
  exact ⟨ha,(le_mul_of_one_le_right (abs_nonneg _) (Axis.im h)).trans hb⟩

end Ratio
end Hepta.Arc

