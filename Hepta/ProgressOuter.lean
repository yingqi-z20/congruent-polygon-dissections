module
public import Hepta.ProgressWheel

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
  (hp : (M.t+(M.u:ℂ)*g p)^7=1)
include hap h₀ h hp

theorem outer_mixed (hr : M.rev=true) : M.h < 24 := by
  by_contra! hh
  have hs := M.six hr
  have wh := M.outer_wheel w g hap hs (by decide) (by
    intro n
    simpa using M.repeat_six w g hap h₀ n)
  obtain ⟨l,hl,hu,he⟩ : ∃ l : ℕ, 1 ≤ l ∧ l ≤ 5 ∧ M.lit w g l := by
    rcases (M.cascade w g hap h₀).2.2.2.1 hr with he|he
    · exact ⟨1,by decide,by decide,he⟩
    exact ⟨5,by decide,by decide,he⟩
  have hn : 4 ≤ M.h/6 := by omega
  have hd := wh.extra h hn hp (M.a^l) (by
    intro d hd
    obtain ⟨n,_,rfl⟩ := of_primitive (by omega : 0<M.h/6)
      ((M.generator hap).pow_of_dvd (by decide : 6≠0) hs) hd
    rw [← pow_mul,← pow_add,Nat.add_comm (6*n)]
    exact holds_closed _ _ (M.at_top w g _ (M.repeat_six w g hap he n).1))
  rw [← pow_mul] at hd
  have ht := Nat.le_of_dvd (show 0<l*(M.h/6) by positivity)
    ((M.generator hap).dvd_of_pow_eq_one _ hd)
  have := Nat.mul_le_mul_right (M.h/6) hu
  omega

theorem outer_direct (hr : M.rev=false) : M.h ≤ 21 := by
  have wh := M.outer_wheel w g hap M.three (by decide) (by
    intro n
    simpa using M.repeat_three w g hap hr h₀ n)
  have := M.nine
  have ht := wh.size h (by omega) hp
  have := M.three
  omega

end Hepta.Mirror.Hub

