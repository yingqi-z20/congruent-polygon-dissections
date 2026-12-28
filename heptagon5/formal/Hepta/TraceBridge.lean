module
public import Hepta.TraceTwentyNine

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Trace42
open Complex Jet
open scoped ComplexConjugate

open Hepta.Mirror.Frame
variable {x y z a b w : ℂ}

theorem bridge (hx : x^21=1) (hy : y^21=1) (hz : z^6=1)
    (ux : x*conj x=1) (uy : y*conj y=1) (uz : z*conj z=1)
    (hn : z≠-1) (hm : x^7+y^7=z^7)
    (he : bal (x+y) z) (f : bal (x^29+y^29) (z^29)) : x^6=1 ∧ y^6=1 := by
  have hv : z^29=conj z := by
    have h₁ : z*z^29=1 := by rw [← pow_succ',show 29+1=6*5 by decide,pow_mul,hz,one_pow]
    exact mul_left_cancel₀ (show z≠0 by intro e;rw [e,zero_mul] at uz;exact zero_ne_one uz)
      (h₁.trans uz.symm)
  have e {u : ℂ} (h : u^21=1) : u^29=u*u^7 := by
    rw [show 29=21+(1+7) by decide,pow_add,h,one_mul,pow_add,pow_one]
  rw [hv,e hx,e hy] at f
  rw [pow_succ z 6,hz,one_mul] at hm
  have hx' : (x^7)^3=1 := by rw [← pow_mul,hx]
  have hy' : (y^7)^3=1 := by rw [← pow_mul,hy]
  rcases split hx' hy' hz hm hn with ⟨h,k⟩|⟨h,k⟩
  · rw [h] at hm
    rw [h,mul_one] at f
    exact jump h hy k hm ux uy he f
  rw [h,add_comm] at hm
  rw [h,mul_one,add_comm] at f
  rw [add_comm] at he
  exact And.symm (jump h hx k hm uy ux he f)

end Hepta.Mirror.Trace42

