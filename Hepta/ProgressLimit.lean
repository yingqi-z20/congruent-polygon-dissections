module
public import Hepta.ProgressAxis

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

theorem radial_impossible (hh : 9<M.h) {z q : ℂ} (hq : q^7=1) (hz : z≠0)
    (ha : (conj z/z)^M.h=1)
    (he : (M.u:ℂ)*z/q=conj ((M.u:ℂ)*z/q)) : False := by
  have hn : q≠0 := fun h => by simp [h] at hq
  have hu := Circle.coe_ne_zero M.u
  have ht : (M.u:ℂ)^2 = q/conj q*(conj z/z) := by
    have hn' := (map_ne_zero conj).mpr hn
    rw [map_div₀,map_mul,← inv_eq_conj (Circle.norm_coe _)] at he
    field_simp at he ⊢
    linear_combination he
  apply M.remote hh
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_one,show 14*M.h=2*(7*M.h) by omega,pow_mul,ht,mul_pow,
    pow_mul,div_pow,hq,← map_pow,hq,map_one,div_one,one_pow,one_mul,pow_mul',ha,one_pow]

variable {ρ : ℂ} (h : Compass ρ) (h₀ : M.lit w g 0)
include hap h₀ h

theorem corner_limit (hp : (M.t+(M.u:ℂ)*g p)^7=1) : M.h ≤ 18 := by
  cases hr : M.rev
  · have hs := M.outer_direct w g hap h h₀ hp hr
    have := M.three
    by_contra! hn
    have he : M.h=21 := by omega
    have wh := M.outer_wheel w g hap M.three (by decide) (by
      intro n
      simpa using M.repeat_three w g hap hr h₀ n)
    obtain ⟨hz,ha⟩ := M.matched_axis w g hap h h₀ hp hr (by omega)
    exact M.radial_impossible (by omega) hp hz ha (wh.exact_seven h (by omega) hp)
  have hs := M.outer_mixed w g hap h h₀ hp hr
  have := M.six hr
  omega

theorem inner_no_vertex {a : Circle} (ha : a^M.h=1) (hp : ((M.c:ℂ)+(a:ℂ)*g p)^7=1) :
    False := by
  have hn := M.nine
  have := (M.inner_wheel w g hap h₀ ha).size h (by omega) hp
  omega

end Hepta.Mirror.Hub

