module
public import Hepta.DistanceEnds

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}


open Q42 Set

theorem not_origin : M.c ≠ 0 := by
  intro hc
  obtain ⟨p,hp,hn⟩ : ∃ p, M.cluster p ∧ ‖p‖=1 := by
    have h : Compass (root 42) := ⟨root_primitive (by decide),isolating⟩
    rcases M.gate h with he|he
    · exact ⟨_,he.2,norm_one⟩
    exact ⟨_,he.2,h.un _⟩
  obtain ⟨z,hz,he⟩ := M.three_points hp
  have ha := M.central hz
  have hb := M.along 2 hz
  rw [hc,ofReal_zero,sub_zero,hn] at he
  rw [hc,ofReal_zero,zero_add] at ha
  rw [M.left,hc,ofReal_zero,zero_add] at hb
  have ht := unit_crown hb (by rw [norm_mul,Circle.norm_coe,he,one_mul])
  rw [mul_pow,unit_crown ha he,mul_one] at ht
  exact M.no_fourteen (Circle.ext (by
    rw [Circle.coe_pow,Circle.coe_one,show 14=7*2 by decide,pow_mul,ht,one_pow]))

theorem extreme {p : ℂ} (hp : p∈crown 7 1)
    (hm : ∀ x ∈ crown 7 1, ‖x-M.c‖ ≤ ‖p-M.c‖) : ¬ M.cluster p := by
  intro h
  obtain ⟨z,hz,he⟩ := M.three_points h
  have hd {x : ℂ} (hx : x∈Hepta.frame 7 1) (hh : ‖x-M.c‖=‖z‖) : x=p ∨ x=conj p := by
    have hk := hh.trans he
    have ha := distance_crown M.c hx (fun w hw => (hm w hw).trans_eq hk.symm)
    apply same_side ha hp
    apply mul_right_cancel₀ M.not_origin
    exact le_antisymm ((distance_side hp ha M.c).mp hk.ge) ((distance_side ha hp M.c).mp hk.le)
  have hn : z≠0 := by
    intro hj
    have ht : p-(M.c:ℂ)=0 := norm_eq_zero.mp (by rw [← he,hj,norm_zero])
    have hu : (1:ℂ)=M.c := sub_eq_zero.mp (norm_le_zero_iff.mp
      (by simpa only [ht,norm_zero] using hm 1 (by exact (rfl : (1:ℂ)^7=1^7))))
    have hv' : root 7 ∈ crown 7 1 := (root_primitive (by decide : 0<7)).pow_eq_one.trans (one_pow _).symm
    have hv : root 7=(M.c:ℂ) := sub_eq_zero.mp (norm_le_zero_iff.mp
      (by simpa only [ht,norm_zero] using hm (root 7) hv'))
    exact (root_primitive (by decide : 0<7)).ne_one (by decide) (hv.trans hu.symm)
  have ha := M.along 2 hz
  have hb := M.along 3 hz
  rw [M.left] at ha
  rw [M.right] at hb
  have h₁ := hd (M.central hz) (by rw [add_sub_cancel_left])
  have h₂ := hd ha (by rw [add_sub_cancel_left,norm_mul,Circle.norm_coe,one_mul])
  have h₃ := hd hb (by rw [add_sub_cancel_left,norm_mul,Circle.norm_coe,one_mul])
  have h₄ : (M.a:ℂ)≠1 := by
    intro e
    exact M.first_two.1 (by rw [show M.a=1 from Circle.ext e,one_pow])
  have h₅ : (M.b:ℂ)≠1 := by
    intro e
    exact M.first_two.2.1 (by rw [show M.b=1 from Circle.ext e,one_pow])
  have h₆ : (M.a:ℂ)≠M.b := fun e => M.first_two.2.2 (by rw [Circle.ext e])
  have h₇ : (M.a:ℂ)*z≠z := fun e => h₄ (mul_right_cancel₀ hn (e.trans (one_mul _).symm))
  have h₈ : (M.b:ℂ)*z≠z := fun e => h₅ (mul_right_cancel₀ hn (e.trans (one_mul _).symm))
  have h₉ : (M.a:ℂ)*z≠M.b*z := fun e => h₆ (mul_right_cancel₀ hn e)
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    first | exact h₇ (add_left_cancel (h₂.trans h₁.symm))
          | exact h₈ (add_left_cancel (h₃.trans h₁.symm))
          | exact h₉ (add_left_cancel (h₂.trans h₃.symm))

end Hepta.Mirror.Hub

