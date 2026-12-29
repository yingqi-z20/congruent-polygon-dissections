module
public import Hepta.ArcRatio

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


theorem floor_bound (x d : ℤ) (hd : 0<d) :
    |(x:ℝ)-((x/d:ℤ):ℝ)*d| ≤ d := by
  have hv := Int.emod_nonneg x hd.ne'
  have hu := Int.emod_lt_of_pos x hd
  have he := Int.emod_add_mul_ediv x d
  rw [mul_comm]
  exact_mod_cast (show |x-d*(x/d)| ≤ d by
    rw [show x-d*(x/d)=x%d by omega,abs_of_nonneg hv]
    exact hu.le)

def Ratio.round (v : Ratio) (n : ℕ) :=
  (v.a*C (n%42)+v.b*(C ((n+7)%42)-C ((n+35)%42))) / v.d

def project (x j : ℤ) (n : ℕ) : ℤ := (Ratio.use x j).round n

theorem Ratio.round_ok (h : Compass ρ) (n : ℕ) {z : ℂ} {p : Ratio}
    (hp : p.Has ρ z) (hz : ‖z‖=1) :
    |(ρ^n*z).re * (H:ℝ) - p.round n| ≤ 4 := by
  obtain ⟨ha,hb⟩ := bounds h hp hz
  have h₁ := mulAbs ha (h.estimate n)
  have h₂ := mulAbs hb (subAbs (h.estimate (n+7)) (h.estimate (n+35)))
  have h₃ := floor_bound (p.a*C (n%42)+p.b*(C ((n+7)%42)-C ((n+35)%42))) p.d hp.1
  change |(_ : ℝ) - (p.round n:ℝ)*p.d| ≤ _ at h₃
  push_cast at h₃
  have he : (ρ^n*z).re * p.d =
      (p.a:ℝ)*(ρ^n).re + p.b*((ρ^(n+7)).re-(ρ^(n+35)).re) := by
    have eq : ρ^n*z*p.d =
        (p.a:ℂ)*ρ^n+p.b*(ρ^(n+7)-ρ^(n+35)) := by
      rw [mul_assoc,hp.2,vertical,pow_add,pow_add]
      ring
    simpa only [mul_re,add_re,sub_re,intCast_re,intCast_im,zero_mul,mul_zero,
      sub_zero] using congrArg Complex.re eq
  have hh := addAbs (addAbs h₁ h₂) h₃
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < p.d by exact_mod_cast hp.1)
  rw [← abs_of_pos (show (0:ℝ) < p.d by exact_mod_cast hp.1),← abs_mul]
  rw [abs_of_pos (show (0:ℝ) < p.d by exact_mod_cast hp.1)] -- right-hand side
  rw [abs_le] at hh ⊢
  constructor
  · linarith only [hh.1,congrArg (fun r : ℝ => r*H) he]
  · linarith only [hh.2,congrArg (fun r : ℝ => r*H) he]

theorem project_ok (h : Compass ρ) (x j : ℤ) (n : ℕ) :
    |(ρ^n*unit ρ (eval x)^j).re * (H:ℝ) - project x j n| ≤ 4 :=
  Ratio.round_ok h n (Ratio.use_ok h x j) (by rw [norm_zpow,unit_one h,one_zpow])

end Hepta.Arc

