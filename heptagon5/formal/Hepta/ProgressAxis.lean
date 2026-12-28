module
public import Hepta.ProgressReverse

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Q42 Filter
variable (hap : M.a*M.b=1)

variable {ρ : ℂ} (h : Compass ρ) (h₀ : M.lit w g 0)
  (hp : (M.t+(M.u:ℂ)*g p)^7=1) (hr : M.rev=false)
include hap h₀ h hp hr

theorem matched_coset (hh : 12≤M.h) :
    g p ≠ 0 ∧ ∃ l, (l=1 ∨ l=2) ∧ ((conj (g p)/g p)/(M.a:ℂ)^l)^(M.h/3)=1 := by
  have wh := M.outer_wheel w g hap M.three (by decide) (by
    intro n
    simpa using M.repeat_three w g hap hr h₀ n)
  have hz : g p≠0 := by
    have hh' := wh.nonzero (by omega) hp
    rw [spin_apply] at hh'
    exact right_ne_zero_of_mul hh'
  obtain ⟨l,hl,he⟩ := M.reverse_class w g hap hr h₀
  let a : Circle := ⟨conj (g p)/g p/(M.a:ℂ)^l,by
    change _ ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,norm_div,norm_conj,norm_pow,
      Circle.norm_coe,one_pow,div_one,div_self (norm_ne_zero_iff.mpr hz)]⟩
  have ha : a^(M.h/3)=1 := by
    apply wh.extra h (by omega) hp
    intro d hd
    have hb := M.at_bot w g _ (he d⁻¹ (by rw [inv_pow,hd,inv_one]))
    have hw : ((↑(d*a):ℂ)*spin g M.u p) =
        (M.u:ℂ)*conj (((↑(d⁻¹*M.a^l):ℂ))*g p) := by
      rw [spin_apply,Circle.coe_mul,Circle.coe_mul,Circle.coe_inv,Circle.coe_pow,
        map_mul,map_mul,map_pow,inv_eq_conj (Circle.norm_coe d),conj_conj,
        ← inv_eq_conj (Circle.norm_coe M.a),inv_pow]
      change (d:ℂ)*(conj (g p)/g p/(M.a:ℂ)^l)*_ = _
      have hu := Circle.coe_ne_zero M.a
      field_simp
    rwa [hw]
  exact ⟨hz,l,hl,by change (a:ℂ)^(M.h/3)=1;rw [← Circle.coe_pow,ha,Circle.coe_one]⟩

theorem matched_axis (hh : 12≤M.h) : g p ≠ 0 ∧ (conj (g p)/g p)^M.h=1 := by
  obtain ⟨hz,l,_,ha⟩ := M.matched_coset w g hap h h₀ hp hr hh
  have ht : (conj (g p)/g p/(M.a:ℂ)^l)^M.h=1 := by
    conv_lhs => rhs; rw [← Nat.div_mul_cancel M.three]
    rw [pow_mul,ha,one_pow]
  rw [div_pow,pow_right_comm _ l M.h,← Circle.coe_pow,M.roots.1,Circle.coe_one,one_pow,
    div_one] at ht
  exact ⟨hz,ht⟩

end Hepta.Mirror.Hub

