module
public import Hepta.Projection28

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Trace42
open Complex Jet
open scoped ComplexConjugate

variable {x y z a b w : ℂ}

theorem cubic (hx : x^3=1) (hn : x≠1) : x^2+x+1=0 :=
  (mul_eq_zero.mp (show (x-1)*(x^2+x+1)=0 by linear_combination hx)).resolve_left (sub_ne_zero.mpr hn)

theorem split (hx : x^3=1) (hy : y^3=1) (hz : z^6=1) (he : x+y=z) (hn : z≠-1) :
    (x=1 ∧ y≠1) ∨ (y=1 ∧ x≠1) := by
  have hxy : x ≠ y := by
    intro h
    rw [← he,← h,← two_mul,mul_pow,show 6=3*2 by decide,pow_mul x,hx] at hz
    norm_num at hz
  by_cases h : x=1
  · exact .inl ⟨h,h ▸ hxy.symm⟩
  right
  refine ⟨?_,h⟩
  by_contra hh
  have hw : x+y+1=0 := (mul_eq_zero.mp
    (show (x-y)*(x+y+1)=0 by linear_combination cubic hx h - cubic hy hh)).resolve_left
      (sub_ne_zero.mpr hxy)
  rw [he] at hw
  exact hn (eq_neg_of_add_eq_zero_left hw)

theorem seventh (hx : x^7=1) (hc : x*conj x=1)
    (h : (1+x)*(1+conj x)=1 ∨ (1+x)*(1+conj x)=4) : x=1 := by
  rcases h with e|e
  · have he : x^2+x+1=0 := by linear_combination x*e - (1+x)*hc
    have h₃ : x^3=1 := by linear_combination (x-1)*he
    rwa [show 7=3*2+1 by decide,pow_succ,pow_mul,h₃,one_pow,one_mul] at hx
  have he : (x-1)^2=0 := by linear_combination x*e - (1+x)*hc
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

theorem rotate (hw : w^2+w+1=0) (hn : w≠1)
    (h : (a+1)*(b+1)=3) (h' : (a+w)*(b+conj w)=3) (hu : w*conj w=1) :
    a=w*b ∧ (a*b=1 ∨ a*b=4) := by
  have hc : conj w=w^2 := by
    have hh : w*(conj w-w^2)=0 := by linear_combination hu - (w-1)*hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by intro e;rw [e,zero_mul] at hu;exact zero_ne_one hu))
  have he : (1-w^2)*(a-w*b)=0 := by
    linear_combination h-h' + hu + a*hc + b*(w-1)*hw
  have hs : w^2≠1 := by
    intro e
    rcases sq_eq_one_iff.mp e with hw'|hw'
    · exact hn hw'
    rw [hw'] at hw
    norm_num at hw
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hs.symm))
  refine ⟨ha,?_⟩
  have hk : (a+b)^2=a*b := by rw [ha];linear_combination b^2*hw
  have hd : (a*b-1)*(a*b-4)=0 := by linear_combination (a*b-2-(a+b))*h + hk
  simpa only [mul_eq_zero,sub_eq_zero] using hd

end Hepta.Mirror.Trace42

