module
public import Hepta.WingAlg19
public import Hepta.WingAlg22
public import Hepta.Triad42
public import Hepta.RotationOrder
public import Hepta.Exclude28

@[expose] public section
noncomputable section
namespace Hepta
open Complex
open scoped ComplexConjugate


namespace Layout

theorem not_period42 (L : Layout 7) : ¬ L.Period 42 := by
  intro hp
  obtain ⟨U,z,i,he,h⟩ := Triad.two_left hp
  rcases he with rfl|rfl
  · exact Pack.Wing.blocked19 h
  exact Pack.Wing.blocked22 h

theorem not_42 (L : Layout 7) : L.turnOrder ≠ 42 :=
  fun he => L.not_period42 (he ▸ L.period_order)

theorem no_rotation (L : Layout 7) : ¬ L.HasRotation :=
  fun hr => L.not_period42 hr.period42

theorem reflection (L : Layout 7) : L.HasReflection :=
  (L.partner (by decide)).resolve_left L.no_rotation

theorem order_large (L : Layout 7) : 63 ≤ L.turnOrder := by
  have h : L.turnOrder ≠ 21 := by
    intro h
    apply L.not_period42
    intro i j t a he
    have e := L.period_order i j t a he
    rw [h] at e
    rw [show 42=21*2 by decide,pow_mul,e,one_pow]
  have h₁ := L.order_pos
  have h₂ := L.twenty_one
  have h₃ := L.not_42
  omega

theorem Period.large {L : Layout 7} {m : ℕ} (hp : L.Period m) (hm : 0<m) :
    63 ≤ m := L.order_large.trans (L.order_le hm hp)

end Layout

theorem Five.reflected_large (h : Five 7) :
    ∃ L : Layout 7, (∀ z, L.f 0 z=z) ∧ (∀ z, L.f 1 z=conj z) ∧
      ¬L.HasRotation ∧ 21 ∣ L.turnOrder ∧ 63 ≤ L.turnOrder := by
  obtain ⟨L⟩ := h.layout (by decide)
  obtain ⟨U,_,a,b⟩ := Layout.normalize_pair L.reflection
  exact ⟨U,a,b,U.no_rotation,U.twenty_one,U.order_large⟩

end Hepta

