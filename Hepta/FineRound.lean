module
public import Hepta.FineCos
public import Hepta.ArcRound

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

open Petal Arc

def round (v : Ratio) (n : ℕ) :=
  (v.a*cosine (n%1260)+v.b*(cosine ((n+210)%1260)-cosine ((n+1050)%1260))) / v.d

def project (x j : ℤ) (n : ℕ) : ℤ := round (Ratio.use x j) n

theorem round_ok (n : ℕ) {z : ℂ} {p : Ratio}
    (hp : p.Has ρ z) (hz : ‖z‖=1) :
    |(ζ^n*z).re * (H:ℝ) - round p n| ≤ 4 := by
  obtain ⟨ha,hb⟩ := Ratio.bounds main hp hz
  have h₁ := mulAbs ha (estimate n)
  have h₂ := mulAbs hb (subAbs (estimate (n+210)) (estimate (n+1050)))
  have h₃ := floor_bound (p.a*cosine (n%1260)+p.b*(cosine ((n+210)%1260)-cosine ((n+1050)%1260))) p.d hp.1
  change |(_ : ℝ) - (round p n:ℝ)*p.d| ≤ _ at h₃
  push_cast at h₃
  have he : (ζ^n*z).re * p.d =
      (p.a:ℝ)*(ζ^n).re + p.b*((ζ^(n+210)).re-(ζ^(n+1050)).re) := by
    have eq : ζ^n*z*p.d =
        (p.a:ℂ)*ζ^n+p.b*(ζ^(n+210)-ζ^(n+1050)) := by
      rw [mul_assoc,hp.2,vertical,pow_add,pow_add,show 1050=30*35 by decide,show 210=30*7 by decide,pow_mul,pow_mul,thirtieth]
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

theorem project_ok (x j : ℤ) (n : ℕ) :
    |(ζ^n*unit ρ (eval x)^j).re * (H:ℝ) - project x j n| ≤ 4 :=
  round_ok n (Ratio.use_ok main x j) (by rw [norm_zpow,unit_one main,one_zpow])

end Hepta.Fine


