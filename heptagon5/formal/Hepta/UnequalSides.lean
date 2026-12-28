module
public import Hepta.CenterWeights

@[expose] public section
noncomputable section
namespace Hepta.Pencil
open Complex Jet
open scoped ComplexConjugate

open Module Function

theorem skew {a b c : Circle} (h : (a:ℂ)+b+c=0) :
    (a:ℂ)*conj (b:ℂ) - (b:ℂ)*conj (a:ℂ) ≠ 0 := by
  intro e
  rw [← inv_eq_conj (Circle.norm_coe a),← inv_eq_conj (Circle.norm_coe b),
    sub_eq_zero,← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff
      (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)] at e
  have he : a^2=b^2 := by
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_pow,sq,sq,e]
  exact (by decide : ¬3 ∣ 2) (Gr.triangle_three h he)

theorem unequal {a b c x y z : ℂ} (ha : a+b+c=0) (hab : a*conj b-b*conj a≠0)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    let p := a*x + b*y + c*z
    let q := a*conj x + b*conj y + c*conj z
    p*conj p ≠ q*conj q := by
  dsimp only
  intro e
  have hn {t : ℂ} (ht : ‖t‖=1) : t≠0 := by intro he;rw [he,norm_zero] at ht;exact zero_ne_one ht
  have h₀ := hn hx
  have h₁ := hn hy
  have h₂ := hn hz
  have hw := mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy)
    (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz)) hab
  apply hw
  rw [eq_neg_of_add_eq_zero_right ha] at e
  simp only [map_add,map_mul,map_neg,starRingEnd_self_apply] at e
  rw [← inv_eq_conj hx,← inv_eq_conj hy,← inv_eq_conj hz] at e
  field_simp at e
  linear_combination -e

end Hepta.Pencil

