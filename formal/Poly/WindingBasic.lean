module

public import Poly.Basic

@[expose] public section

/-! Signed vertical-ray edge counts expressed as endpoint potentials. -/

noncomputable section
namespace Poly.Winding
open Set

def det (d z : ℂ) : ℝ := d.re*z.im - d.im*z.re

def tri (a b c : ℂ) := convexHull ℝ ({a,b,c} : Set ℂ)

def weight (z d p : ℂ) : ℤ := if p.re < z.re ∧ 0 < d.re * det d (z-p) then 1 else 0

def edge (z a b : ℂ) := weight z (b-a) a - weight z (b-a) b

def Good (z a b c : ℂ) : Prop :=
  z.re ≠ a.re ∧ z.re ≠ b.re ∧ z.re ≠ c.re ∧ det (b-a) (z-a) ≠ 0 ∧
    det (c-b) (z-b) ≠ 0 ∧ det (a-c) (z-c) ≠ 0

end Poly.Winding
