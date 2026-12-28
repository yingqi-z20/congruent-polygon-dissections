module
public import Hepta.AnglesSix

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}


namespace Triple
variable {F} (T : Triple F)


def η : Circle := F.u T.x / F.u T.z

theorem left : F.u T.x = T.η * F.u T.z := by simp [η]

theorem right : F.u T.y = T.η⁻¹ * F.u T.z := by
  have h₁ := T.angle
  have h₂ := congrArg conj T.angle
  rw [T.left,Circle.coe_mul] at h₁
  rw [T.left,Circle.coe_mul,map_add,map_mul,← inv_eq_conj (Circle.norm_coe _),
    ← inv_eq_conj (Circle.norm_coe _),← inv_eq_conj (Circle.norm_coe _)] at h₂
  have ht := Circle.coe_ne_zero T.η
  have hz := Circle.coe_ne_zero (F.u T.z)
  have hy := Circle.coe_ne_zero (F.u T.y)
  field_simp at h₂
  apply Circle.ext
  rw [Circle.coe_mul,Circle.coe_inv]
  field_simp
  linear_combination h₁ - h₂

theorem sum : (T.η:ℂ)+conj (T.η:ℂ)=1 := by
  have h := T.angle
  rw [T.left,T.right,Circle.coe_mul,Circle.coe_mul,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _),
    ← add_mul] at h
  exact mul_right_cancel₀ (Circle.coe_ne_zero (F.u T.z)) (by rw [h,one_mul])

theorem eqn : (T.η:ℂ)^2 - T.η + 1 = 0 := by
  have he : (T.η:ℂ)*conj (T.η:ℂ)=1 := by rw [mul_conj',Circle.norm_coe];norm_num
  linear_combination (T.η:ℂ)*T.sum - he

theorem primitive : IsPrimitiveRoot (T.η:ℂ) 6 := by
  have h₃ : (T.η:ℂ)^3 = -1 := by linear_combination ((T.η:ℂ)+1)*T.eqn
  have h₆ : (T.η:ℂ)^6 = 1 := by rw [show 6=3*2 by decide,pow_mul,h₃];norm_num
  have hn : (T.η:ℂ)≠1 := by intro e;rw [e] at h₃;norm_num at h₃
  have hu : (T.η:ℂ)^2≠1 := by
    intro e
    have he : (T.η:ℂ) = 2 := by linear_combination e-T.eqn
    rw [he] at e
    norm_num at e
  apply (IsPrimitiveRoot.iff (by decide : 0<6)).mpr
  refine ⟨h₆,fun k hk hl he => ?_⟩
  interval_cases k
  · rw [pow_one] at he; exact hn he
  · exact hu he
  · rw [h₃] at he; norm_num at he
  · exact hu (by linear_combination h₆-(T.η:ℂ)^2*he)
  · exact hn (by linear_combination h₆-(T.η:ℂ)*he)

theorem diff : (T.η:ℂ)-conj (T.η:ℂ) ≠ 0 := by
  rw [← inv_eq_conj (Circle.norm_coe _)]
  intro e
  have he : (T.η:ℂ)^2=1 := by
    rw [sq]
    exact (congrArg (· * (T.η:ℂ)) (sub_eq_zero.mp e)).trans (inv_mul_cancel₀ (Circle.coe_ne_zero _))
  exact (by decide : ¬6∣2) (T.primitive.dvd_of_pow_eq_one _ he)

theorem normalized (X Y : ℂ) : ∃ p : ℂ, X-T.η*p=conj (X-T.η*p) ∧
    Y-conj (T.η:ℂ)*p=conj (Y-conj (T.η:ℂ)*p) := by
  let a := (T.η:ℂ)
  let b := conj a
  let d := a-b
  have hd : d≠0 := T.diff
  have he : a^2-b^2=d := by unfold d; linear_combination (a-b)*T.sum
  let p := (a*(X-conj X)-b*(Y-conj Y))/d
  have hp : p*d = a*(X-conj X)-b*(Y-conj Y) := div_mul_cancel₀ _ hd
  have hq : conj p*d = b*(X-conj X)-a*(Y-conj Y) := by
    have hu := congrArg conj hp
    simp only [d,b,map_mul,map_sub,conj_conj] at hu ⊢
    linear_combination -hu
  refine ⟨p,?_,?_⟩
  · change X-a*p=conj (X-a*p)
    rw [map_sub,map_mul]
    change X-a*p=conj X-b*conj p
    apply mul_right_cancel₀ hd
    linear_combination -a*hp + b*hq - (X-conj X)*he
  · change Y-b*p=conj (Y-b*p)
    rw [map_sub,map_mul,show conj b = a from conj_conj _]
    apply mul_right_cancel₀ hd
    linear_combination -b*hp + a*hq - (Y-conj Y)*he

end Triple
end Hepta.Mirror.Frame

