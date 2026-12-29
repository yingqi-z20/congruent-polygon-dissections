module
public import Hepta.HexShort

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


/-- Scaled second-order row after eliminating the even-index variables. -/
def line (C d u z : ℂ) :=
  u^2*(C^2-d^2) + u*((C^2-2*C*d+5*d^2)*u-6*d*(C-d))*z +
    (C^2+2*C*d+5*d^2+6*d*(C+d)*u)*z^2 + (C^2-d^2)*z^3

def other (C d u z : ℂ) :=
  (C^2-d^2) + u^2*(C^2+2*C*d+5*d^2+6*d*(C+d)*u)*z +
    u^5*((C^2-2*C*d+5*d^2)*u-6*d*(C-d))*z^2 + u^8*(C^2-d^2)*z^3

theorem line_eq (C d u z : ℂ) (hu : u≠0) :
    u^2 * line C (-d) u⁻¹ (z*u^2) = other C d u z := by
  unfold line other
  field_simp
  ring

theorem line_infer {C d u z s t x y X R : ℂ} (hs : s*u=z) (ht : t*z=u)
    (hf : (-1+s)*x+(1+t)*y+((C-3*d)/2-C*z)*X=0)
    (hg : (1+s)*x+(-1+t)*y+(C-(C+3*d)/2*z)*X=0)
    (hw : -3/2*(C+d)*x+3/2*(C-d)*y+(-3/4*((C+d)^2+(C-d)^2*z)*X)
      + (2:ℂ)⁻¹*(-3/4*R)=0) :
    line C d u z*X+(z^2+u^2)*R=0 := by
  have hy : 2*(y-x) = ((C-(C+3*d)/2*z)-((C-3*d)/2-C*z))*X := by
    linear_combination hf-hg
  have hx : 2*(z^2+u^2)*x =
      -z*u*(((C-3*d)/2-C*z)+(C-(C+3*d)/2*z))*X-2*u^2*(y-x) := by
    linear_combination z*u*(hf+hg) - 2*z*x*hs - 2*u*y*ht
  unfold line
  linear_combination -8/3*(z^2+u^2)*hw - 4*d*hx +
    (2*(C-d)*(z^2+u^2) + 4*d*u^2)*hy

end Hepta.Mirror.Hex

