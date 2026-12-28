module
public import Hepta.ProgressFirst
public import Hepta.RailOrbit

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

theorem bend_phase : M.bend^M.F.r=1 := by
  have he := M.coincide.mp M.F.basic
  rw [bend,mul_pow]
  cases hr : M.rev with
  | true =>
    simp [center,hr] at he
    exact (monic (by rw [Circle.coe_pow,Circle.coe_pow]; exact he)).1
  | false =>
    simp [center,hr] at he
    have h := (monic (x:=-(M.a^M.F.r)) (y:=-(M.b^M.F.r)) (by
      rw [Circle.coe_neg,Circle.coe_neg,Circle.coe_pow,Circle.coe_pow]
      linear_combination -he)).1
    apply Circle.ext
    rw [← h,Circle.coe_mul,Circle.coe_mul,Circle.coe_neg,Circle.coe_neg,neg_mul_neg]

theorem phase_root : IsPrimitiveRoot (M.a^M.F.r) M.F.d := by
  refine ⟨?_,fun i hi => ?_⟩
  · rw [← pow_mul,← M.F.frequency_period,← h,M.roots.1]
  have he := M.bend_phase
  rw [bend,mul_pow] at he
  have hb : M.b^M.F.r=(M.a^M.F.r)⁻¹ := eq_inv_of_mul_eq_one_right he
  have ht : M.h∣M.F.r*i := M.rel.mpr ⟨by rw [pow_mul,hi],by rw [pow_mul,hb,inv_pow,hi,inv_one]⟩
  rw [h,M.F.frequency_period] at ht
  have hp : 0<M.F.r := Nat.pos_of_ne_zero fun h => by
    have ha := M.first_two.1
    simp [h] at ha
  exact (Nat.mul_dvd_mul_iff_left hp).mp ht

theorem third_bend (hr : M.rev=false) (hd : orderOf M.bend=3) :
    3∣M.F.r ∧ (M.a^M.F.r=M.bend ∨ M.a^M.F.r=M.bend^2) := by
  have ha : IsPrimitiveRoot (M.a^M.F.r) 3 := by
    simpa [Frame.d,M.uniform.mpr hr] using M.phase_root
  have he := orderOf_dvd_iff_pow_eq_one.mpr M.bend_phase
  rw [hd] at he
  refine ⟨he,?_⟩
  have hb := IsPrimitiveRoot.orderOf M.bend
  rw [hd] at hb
  obtain ⟨k,hk,h⟩ := of_primitive (by decide) hb ha.pow_eq_one
  interval_cases k
  · have h₀ := M.first_two.1
    rw [mul_comm,pow_mul,← h,pow_zero,one_pow] at h₀
    contradiction
  · left
    simpa using h.symm
  right
  exact h.symm

end Hepta.Mirror.Hub

