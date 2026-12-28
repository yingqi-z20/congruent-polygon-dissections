module
public import Hepta.CornerRay

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}

structure Mark (ρ : ℂ) (B : Set ℂ) (x z : ℂ) : Prop where
  unit : ‖x‖=1
  mem : z ∈ B
  fit : ∀ w ∈ B, 1+x*(w-z) ∈ frame 7 1
  ray : ∃ r : ℝ, 0<r ∧ z+conj x*(r*(ρ^6-1)) ∈ B

namespace Mark
variable {B : Set ℂ} {z w : ℂ}

theorem separated (hz : Mark ρ B x z) (hw : Mark ρ B y w)
    (h : Compass ρ) (hn : x ≠ y) :
    2*|(ρ^3).im| ≤ ‖x-y‖ := by
  by_cases he : w=z
  · subst w
    obtain ⟨s,hs,a⟩ := hz.ray
    obtain ⟨t,ht,b⟩ := hw.ray
    apply h.shared_ray hz.unit hw.unit hn hs ht
    · simpa only [add_sub_cancel_left,mul_assoc] using hw.fit _ a
    simpa only [add_sub_cancel_left,mul_assoc] using hz.fit _ b
  exact h.arc_separate hz.unit hw.unit (sub_ne_zero.mpr he) (hz.fit _ hw.mem)
    (by rw [neg_sub]; exact hw.fit _ hz.mem)

theorem of_ray {p u t : ℂ} (hp : p^7=1) (hu : ‖u‖=1) (hz : z∈B) (he : t+u*z=p)
    (hf : ∀ w∈B, t+u*w∈frame 7 1) {r : ℝ} (hr : 0<r)
    (hw : w∈B) (hm : t+u*w=p*(1+r*(ρ^6-1))) : Mark ρ B (u/p) z := by
  have hn : ‖p‖=1 :=
    crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) (hp.trans (one_pow _).symm)
  have hp' := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hx : ‖u/p‖=1 := by rw [norm_div,hu,hn,div_one]
  have ha (y : ℂ) : p*(1+u/p*(y-z))=t+u*y := by
    rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ hp',← he]
    ring
  refine ⟨hx,hz,fun y hy => (spin_frame hp).mp (by rw [ha]; exact hf y hy),r,hr,?_⟩
  have h₀ : u/p*(w-z)=r*(ρ^6-1) := add_left_cancel (mul_left_cancel₀ hp' ((ha w).trans hm))
  rw [← h₀,← inv_eq_conj hx,inv_mul_cancel_left₀ (norm_ne_zero_iff.mp
    (hx.trans_ne one_ne_zero)),add_sub_cancel]
  exact hw

end Mark
end Hepta.Q42

