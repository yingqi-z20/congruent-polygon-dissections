module
public import Hepta.Galois

@[expose] public section
noncomputable section
namespace Hepta.Num
open Finset

variable {K : Type*} [Field K] {a b c z : K}

def triple (a b c : K) := (a+b+c) * (a⁻¹+b⁻¹+c⁻¹)
def mixed (a b c : K) := (a+b+c)^3 / (a*b*c) + (a⁻¹+b⁻¹+c⁻¹)^3 * (a*b*c)
def tracePair (z : K) := z + z⁻¹
def pair (z : K) := 2 + tracePair z

theorem pair_ratio (ha : a ≠ 0) (hb : b ≠ 0) :
    (a+b)*(a⁻¹+b⁻¹) = pair (a/b) := by
  unfold pair tracePair
  field_simp
  ring

theorem pair_square (hz : z ≠ 0) : pair (z^2) = (pair z-2)^2 := by
  unfold pair tracePair
  field_simp
  ring

theorem pair_neg (z : K) : pair (-z) = 4 - pair z := by
  simp only [pair,tracePair,inv_neg]
  ring

theorem square_triple (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    triple (a^2) (b^2) (c^2) = triple a b c ^ 2 - 2 * mixed a b c + 4 * triple a b c := by
  unfold triple mixed
  field_simp
  ring

theorem square_mixed (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    mixed (a^2) (b^2) (c^2) =
    mixed a b c ^ 2 - 2 * triple a b c ^ 3 - 6 * triple a b c * mixed a b c +
      24 * triple a b c ^ 2 - 8 * mixed a b c := by
  let s := a+b+c
  let t := a⁻¹+b⁻¹+c⁻¹
  let p := a*b*c
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have he : a^2+b^2+c^2 = s^2 - 2*p*t := by
    dsimp [s,p,t]
    field_simp
    ring
  have hf : (a^2)⁻¹+(b^2)⁻¹+(c^2)⁻¹ = t^2 - 2*s/p := by
    dsimp [s,p,t]
    field_simp
    ring
  rw [mixed,he,hf,show a^2*b^2*c^2 = p^2 by dsimp [p]; ring]
  change _ = (s^3/p+t^3*p)^2 - 2*(s*t)^3 - 6*(s*t)*(s^3/p+t^3*p) +
    24*(s*t)^2 - 8*(s^3/p+t^3*p)
  field_simp
  ring

/-- When the ratio on the side with two points changes sign under
squaring, the three points have a primitive cube root as a ratio. -/
theorem triangle_product (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (1 + tracePair (a/b)) * (1 + tracePair (b/c)) * (1 + tracePair (c/a)) =
      triple a b c ^ 2 - mixed a b c := by
  unfold triple mixed tracePair
  field_simp
  ring

theorem ratio_cubic (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let t := tracePair (a/b)
    let x := triple a b c
    let d := mixed a b c
    t^3 - (x-3)*t^2 + (d-5*x+3)*t - (x^2-2*d+4*x-1) = 0 := by
  dsimp only [triple,mixed,tracePair]
  field_simp
  ring

theorem ratio_five (hz : z ≠ 0) (h : tracePair z ^ 2 + tracePair z - 1 = 0) :
    z^5 = 1 := by
  unfold tracePair at h
  field_simp at h
  linear_combination (z-1)*h

theorem fifth_triple (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : mixed a b c = 4 * triple a b c - 2)
    (hx : triple a b c ^ 2 - 3 * triple a b c + 1 = 0) : a^5 = b^5 := by
  have hp := ratio_cubic ha hb hc
  let x := triple a b c
  let t := tracePair (a/b)
  have he : (t-x+2)^2 * (t-1+x) = 0 := by
    change t^3 - (x-3)*t^2 + (mixed a b c-5*x+3)*t - (x^2-2*mixed a b c+4*x-1) = 0 at hp
    change mixed a b c = 4*x-2 at hd
    change x^2-3*x+1 = 0 at hx
    rw [hd] at hp
    linear_combination hp + (x-t-1) * hx
  have hu : t^2 + t - 1 = 0 := by
    have hu : (t-x+2) * (t-1+x) = 0 :=
      (mul_eq_zero.mp he).elim (fun e => mul_eq_zero.mpr (.inl (eq_zero_of_pow_eq_zero e)))
        (fun e => mul_eq_zero.mpr (.inr e))
    change x^2-3*x+1 = 0 at hx
    linear_combination hu + hx
  have e := ratio_five (div_ne_zero ha hb) hu
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hb)] at e
  exact e

end Hepta.Num

