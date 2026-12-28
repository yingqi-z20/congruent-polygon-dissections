module
public import Hepta.WheelSum

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}


namespace Compass
variable (h : Compass ρ)
include h

theorem sixth_bound : (ρ^6).re ≤ 13/20 := by
  have ht := abs_le.mp (h.estimate 6)
  norm_num [H,C] at ht
  linarith

theorem wheel_coset {z : ℂ} {n : ℕ} (hn : 4≤n) (hz : z≠0) (a : Circle)
    (hp : ∀ d : Circle, d^n=1 → 1+((↑(d*a):ℂ)-1)*z ∈ frame 7 1) :
    a^n=1 := by
  let : NeZero n := ⟨by omega⟩
  have h₀ := norm_ne_zero_iff.mpr hz
  obtain ⟨d,hd⟩ := cycle_open hn (x:=(a:ℂ)*(z/conj z))
    (by rw [norm_mul,Circle.norm_coe,norm_div,norm_conj,div_self h₀,mul_one])
  by_cases hd' : d.val*a=1
  · have he := congrArg (· ^ n) hd'
    rwa [mul_pow,Cycle.powers,one_mul,one_pow] at he
  have ht := h.wheel_angle hz hd' (hp d.val d.property)
  rw [Circle.coe_mul,mul_assoc] at ht
  exact (hd.not_ge (ht.trans h.sixth_bound)).elim

theorem wheel_seven {z : ℂ}
    (hp : ∀ d : Circle, d^7=1 → 1+((d:ℂ)-1)*z ∈ frame 7 1) : z=conj z := by
  have he (t : ℂ) (ht : t^7=1) (hu : ‖t‖=1) : 1+(t-1)*z ∈ frame 7 1 := by
    let a : Circle := ⟨t,by change t ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right];exact hu⟩
    exact hp a (Circle.ext (by rw [Circle.coe_pow,Circle.coe_one];exact ht))
  have h₁ := he (ρ^6) h.seventh.pow_eq_one (h.un _)
  have h₂ := he (conj (ρ^6)) (by rw [← map_pow,h.seventh.pow_eq_one,map_one])
    (by rw [norm_conj,h.un])
  have h₃ : conj (1+(conj (ρ^6)-1)*z) ∈ flip (frame 7 1) := ⟨_,h₂,rfl⟩
  rw [flip_frame,map_add,map_one,map_mul,map_sub,conj_conj,map_one] at h₃
  have aux (t : ℂ) (h₀ : 1+(ρ^6-1)*t ∈ frame 7 1) : 0 ≤ (ρ^3).im*t.im :=
    h.edge_test (by norm_num : (0:ℝ)<1) (by simpa [mul_comm] using h₀)
  have ha := aux z h₁
  have hb := aux _ h₃
  rw [conj_im,mul_neg] at hb
  exact (conj_eq_iff_im.mpr ((mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hb) ha)).resolve_left
    (abs_pos.mp h.sine))).symm

end Compass
end Hepta.Q42

