module
public import Hepta.ResValue

@[expose] public section
namespace Hepta.High
open Complex
open scoped ComplexConjugate


def phi {R : Type*} [CommRing R] (x : R) :=
  x^12+x^11-x^9-x^8+x^6-x^4-x^3+x+1

theorem prim {z : ℂ} (hz : IsPrimitiveRoot z 42) : phi z = 0 := by
  have hn : z^21+1=0 := by
    apply (mul_eq_zero.mp (show (z^21-1)*(z^21+1)=0 by
      linear_combination hz.pow_eq_one)).resolve_left
    exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hm : z^7+1≠0 := by
    intro h
    apply hz.pow_ne_one_of_pos_of_lt (l:=14) (by decide) (by decide)
    linear_combination (z^7-1)*h
  have hk : z^2-z+1≠0 := by
    intro h
    apply hz.pow_ne_one_of_pos_of_lt (l:=6) (by decide) (by decide)
    linear_combination (z+1)*(z^3-1)*h
  apply (mul_eq_zero.mp (show (z^7+1)*(z^2-z+1)*phi z=0 from ?_)).resolve_left (mul_ne_zero hm hk)
  unfold phi
  linear_combination hn

theorem cyclic {R : Type*} [CommRing R] {x : R} (h : phi x=0) : x^42=1 := by
  unfold phi at h
  linear_combination (x^21-1)*(x^7+1)*(x^2-x+1)*h

abbrev Vec := Fin 12 → ℤ
def shift (v : Vec) : Vec := ![-v 11,v 0-v 11,v 1,v 2+v 11,v 3+v 11,v 4,v 5-v 11,v 6,v 7+v 11,v 8+v 11,v 9,v 10-v 11]
def power : ℕ → Vec
 | 0 => ![1,0,0,0,0,0,0,0,0,0,0,0]
 | i+1 => shift (power i)

set_option maxRecDepth 12000 in
theorem coeff_bound : ∀ i : Fin 42, ∀ j : Fin 12, |power i.val j| ≤ 1 := by
  decide +kernel

def ev {R : Type*} [CommRing R] (x : R) (v : Vec) := ∑ i, (v i:R)*x^i.val

theorem ev_expand {R : Type*} [CommRing R] (x : R) (v : Vec) :
    ev x v = v 0*x^0+v 1*x^1+v 2*x^2+v 3*x^3+v 4*x^4+v 5*x^5+v 6*x^6+v 7*x^7+v 8*x^8+v 9*x^9+v 10*x^10+v 11*x^11 := by
  rw [ev,Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]

theorem step {R : Type*} [CommRing R] (x : R) (h : phi x=0) (v : Vec) :
    ev x (shift v) = x * ev x v := by
  rw [ev_expand,ev_expand]
  norm_num [shift]
  unfold phi at h
  linear_combination -(v 11:R)*h

theorem ev_power {R : Type*} [CommRing R] (x : R) (h : phi x=0) (i : ℕ) :
    ev x (power (i%42)) = x^i := by
  rw [← pow_mod_eq (cyclic h) i]
  generalize i%42=k
  induction k with
  | zero => norm_num [power,ev_expand]
  | succ j ih => rw [power,step x h,ih,pow_succ']

end Hepta.High

