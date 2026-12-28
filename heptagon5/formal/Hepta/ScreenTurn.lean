module
public import Hepta.HighScreen

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

theorem unequal_seventh {x y : Circle} (hx : x^M.h=1) (hy : y^M.h=1)
    (hn : x^(2*M.F.r) ≠ y^(2*M.F.r)) : x^7 ≠ y^7 := by
  intro he
  have ht : (x/y)^7=1 := by rw [div_pow,he,div_self']
  have hu : (x/y)^(M.F.r*6)=1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_trans
    (orderOf_dvd_iff_pow_eq_one.mpr (show (x/y)^M.h=1 by rw [div_pow,hx,hy,div_one]))
    (M.F.six M.F.basic))
  have hh : (x/y)^M.F.r=1 := by
    have hw : (x/y)^(7*M.F.r)=1 := by rw [pow_mul,ht,one_pow]
    rwa [show 7*M.F.r = M.F.r*6+M.F.r by omega,pow_add,hu,one_mul] at hw
  exact hn (div_eq_one.mp (by rw [← div_pow,pow_mul',hh,one_pow]))

theorem tilt_seventh : M.a^7≠1 ∧ M.b^7≠1 ∧ M.a^7≠M.b^7 := by
  have ha := M.unequal_seventh M.roots.1 (one_pow M.h)
  have hb := M.unequal_seventh M.roots.2.1 (one_pow M.h)
  simp only [one_pow] at ha hb
  exact ⟨ha M.first_two.1,hb M.first_two.2.1,
    M.unequal_seventh M.roots.1 M.roots.2.1 M.first_two.2.2⟩

def thirdU (d : Circle) := if M.rev then d else 1

theorem outer_order (hh : 9 < M.h) {d : Circle} (hd : d^M.h=1) :
    M.u ^ 7 ≠ (M.u⁻¹*d)^7 ∧
    ∀ x : Circle, x^M.h=1 → M.u^7≠x^7 ∧ (M.u⁻¹*d)^7 ≠ x^7 := by
  have ht : (M.u^M.h)^7 ≠ 1 := by
    intro he
    apply M.remote hh
    rw [mul_comm,pow_mul,show 14=7*2 by decide,pow_mul,he,one_pow]
  have hv := M.remote hh
  rw [mul_comm,pow_mul,show 14=7*2 by decide,pow_mul,pow_two] at hv
  constructor
  · intro h
    have he := congrArg (fun x : Circle => x ^ M.h) h
    simp only [pow_right_comm _ 7 M.h,mul_pow,hd,one_pow,mul_one,inv_pow] at he
    exact hv (by exact mul_eq_one_iff_eq_inv.mpr he)
  intro x hx
  constructor <;> intro he <;> have hw := congrArg (fun z : Circle => z ^ M.h) he <;>
    simp only [pow_right_comm _ 7 M.h,mul_pow,hd,hx,mul_one,one_pow,inv_pow,inv_eq_one] at hw <;>
    exact ht hw

end Hepta.Mirror.Hub

