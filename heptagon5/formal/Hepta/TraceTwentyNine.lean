module
public import Hepta.TraceFour

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Trace42
open Complex Jet
open scoped ComplexConjugate

open Hepta.Mirror.Frame
variable {x y z a b w : ℂ}

theorem simplify (he : bal (x+y) z) (hz : (1+z)*(1+conj z)=3)
    (hy : y*conj y=1) (f : bal (x+y*w) (conj z)) :
    ((1+x)*conj y+1)*((1+conj x)*y+1)=3 ∧
    ((1+x)*conj y+w)*((1+conj x)*y+conj w)=3 := by
  rw [bal,map_add,← add_assoc,← add_assoc,hz] at he
  rw [bal,map_add,map_mul,← add_assoc,← add_assoc,starRingEnd_self_apply,mul_comm (1+conj z),hz] at f
  constructor
  · linear_combination he + (1+x)*(1+conj x)*hy - hy
  linear_combination f + (1+x)*(1+conj x)*hy - (w*conj w)*hy

theorem jump (hx : x^7=1) (hy : y^21=1) (hw : y^7≠1)
    (hz : 1+y^7=z) (ux : x*conj x=1) (uy : y*conj y=1)
    (he : bal (x+y) z) (f : bal (x+y*y^7) (conj z)) : x^6=1 ∧ y^6=1 := by
  let t := y^7
  have ht : t^3=1 := by rw [show t=y^7 from rfl,← pow_mul,hy]
  have hu : t*conj t=1 := by rw [show t=y^7 from rfl,map_pow,← mul_pow,uy,one_pow]
  have he' := cubic ht hw
  have hr : t+conj t= -1 := by
    have hn : t*(t+conj t+1)=0 := by linear_combination he'+hu
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hn).resolve_left
      (by intro e;rw [e,zero_mul] at hu;exact zero_ne_one hu))
  have h₁ : (1+z)*(1+conj z)=3 := by
    rw [← hz,map_add,map_one]
    change (1+(1+t))*(1+(1+conj t))=3
    linear_combination 2*hr+hu
  obtain ⟨a,b⟩ := simplify he h₁ uy f
  obtain ⟨k,l⟩ := rotate he' hw a b hu
  rw [show (1+x)*conj y*((1+conj x)*y)=(1+x)*(1+conj x) by
    linear_combination (1+x)*(1+conj x)*uy] at l
  have hh := seventh hx ux l
  rw [hh,map_one] at k
  have h₉ : y^9=1 := by
    change (1+1)*conj y=y^7*((1+1)*y) at k
    linear_combination uy-y/2*k
  have h₃ : y^3=1 := by
    rwa [show 21=9*2+3 by decide,pow_add,pow_mul,h₉,one_pow,one_mul] at hy
  rw [hh,one_pow,show 6=3*2 by decide,pow_mul y,h₃,one_pow]
  exact ⟨rfl,rfl⟩

end Hepta.Mirror.Trace42

