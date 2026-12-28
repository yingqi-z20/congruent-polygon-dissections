module
public import Hepta.WheelGerm

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}

namespace Wheel
variable {L : Layout 7} {p t : ℂ} {w : Germ L p} {g : Iso} {n : ℕ}

def radial (p t : ℂ) (g : Iso) := g p / (t+g p)

theorem radial_fit {d : Circle} (ht : holdsAt w g t d) (hp : (t+g p)^7=1) :
    1+((d:ℂ)-1)*radial p t g ∈ frame 7 1 := by
  have hn : t+g p ≠ 0 := fun h => by simp [h] at hp
  apply (spin_frame hp).mp
  rw [radial,mul_add,mul_one,mul_left_comm (t+g p) ((d:ℂ)-1),mul_div_cancel₀ _ hn,
    sub_mul,one_mul,add_assoc,add_sub_cancel]
  exact holds_closed w g ht

variable (hh : Wheel w g t n) (h : Compass ρ)
include hh

theorem radial_ne (hn : 1<n) (hp : (t+g p)^7=1) : radial p t g ≠ 0 :=
  div_ne_zero (hh.nonzero hn hp) (fun he => by simp [he] at hp)

include h

theorem size (hn : 1<n) (hp : (t+g p)^7=1) : n≤7 :=
  h.wheel_size (by omega) (hh.radial_ne hn hp) (fun d hd => radial_fit (hh d hd) hp)

theorem extra (hn : 4≤n) (hp : (t+g p)^7=1) (a : Circle)
    (ha : ∀ d : Circle, d^n=1 → t+(↑(d*a):ℂ)*g p ∈ frame 7 1) : a^n=1 := by
  refine h.wheel_coset hn (hh.radial_ne (by omega) hp) a (fun d hd => ?_)
  have ht : t+g p ≠ 0 := fun h => by simp [h] at hp
  apply (spin_frame hp).mp
  rw [radial,mul_add,mul_one,mul_left_comm (t+g p) ((↑(d*a):ℂ)-1),mul_div_cancel₀ _ ht,
    sub_mul,one_mul,add_assoc,add_sub_cancel]
  exact ha d hd

theorem exact_seven (he : n=7) (hp : (t+g p)^7=1) :
    radial p t g=conj (radial p t g) := by
  subst n
  exact h.wheel_seven (fun d hd => radial_fit (hh d hd) hp)

end Wheel
end Hepta.Q42

