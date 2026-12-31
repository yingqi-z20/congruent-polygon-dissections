module

public import Poly.AreaDihedral

@[expose] public section

/-! The pentagon into six special case. Even with arbitrary translations,
no map exists from the corresponding ring to characteristic three. -/

noncomputable section
namespace Poly.Area
open Hepta Set

def pentagonRing (D : Dissection 5 6) :=
  generated ({root 10} ∪ range (fun i => D.f i 0))

namespace Aligned
variable {D : Dissection 5 6} (H : Aligned D)
include H

theorem pentagon_third : (3:ℂ)⁻¹ ∈ pentagonRing D := by
  have hr : root 10 ∈ pentagonRing D := mem_generated (.inl rfl)
  have hc : ConjClosed (pentagonRing D) := generated_closed _
  have h := H.ring (by decide) (by decide) hc
    (root_mem (by decide) hr (by decide)) (fun i => mem_generated (.inr ⟨i,rfl⟩))
  convert (pentagonRing D).sub_mem ((pentagonRing D).natCast_mem 2) h using 1
  norm_num

theorem pentagon_no_char_three {A : Type*} [Ring A] [Nontrivial A] [CharP A 3]
    (f : pentagonRing D →+* A) : False :=
  no_char_map (p := 3) (by simpa using H.pentagon_third) (by decide) f

theorem pentagon_scale {M : ℕ} (ht : ∀ i, IsIntegral ℤ ((M:ℂ)*D.f i 0)) : 3 ∣ M := by
  have h := H.scaled_dvd (by decide) (by decide) ht
  have h3 : 3 ∣ M^2 * (2*5) := dvd_trans (by decide : 3 ∣ 6) h
  have hp : Nat.Prime 3 := by decide
  exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h3).resolve_right (by decide))

theorem pentagon_not_integral (ht : ∀ i, IsIntegral ℤ (D.f i 0)) : False :=
  (by decide : ¬ 6 ∣ 2*5) (H.dvd (by decide) (by decide) ht)

end Aligned
end Poly.Area
