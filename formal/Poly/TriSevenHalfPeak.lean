module

public import Poly.TriSevenPairs
public import Poly.TriSevenCone

@[expose] public section

/-! In the half-turn case, the shifted corner reaches the maximum
radius. The proof uses the three support coordinates of the triangle. -/
noncomputable section
namespace Poly.TriSeven
open Set Hepta Complex

structure Half (P : Set ℂ) (a b f d e : ℂ) : Prop extends Pairs P a (-a) b f d e where
  nonhalf : b+f ≠ 0

namespace Half

variable {P : Set ℂ} {a b f d e u x y : ℂ} (h : Half P a b f d e)
include h

theorem plus : rot a (shift d P) ⊆ extra P a (-a) b f d e := h.toPairs.tile.sub 0
theorem minus : rot (-a) (shift d P) ⊆ extra P a (-a) b f d e := h.toPairs.tile.sub 1

theorem aunit : ‖a‖ = 1 := h.toPairs.units.1

theorem hexagon (hx : x ∈ shift d P) : a*x ∈ T ∧ -(a*x) ∈ T := by
  rw [← neg_mul]
  exact ⟨h.toPairs.core.inside (h.plus (rotated _ hx)),h.toPairs.core.inside (h.minus (rotated _ hx))⟩

theorem bound (hx : x ∈ shift d P) : normSq x ≤ 1/3 := by
  rw [← rot_norm h.aunit x]
  exact (hex omega_third (h.hexagon hx).1 (h.hexagon hx).2).1

theorem small (hmx : IsMaxOn normSq (shift d P) x) (hy : y ∈ shift e P) :
    normSq y < normSq x :=
  h.toPairs.lower (add_neg_cancel a) h.nonhalf hmx hy

theorem upper (hy : y ∈ extra P a (-a) b f d e) : normSq y ≤ 1/3 := by
  obtain ⟨x,hx,hmx⟩ := shift_peak h.reg h.corner d
  obtain ⟨ha,hc,hb,hf⟩ := h.toPairs.units
  rcases h.toPairs.cover hy with ⟨w,hw,rfl⟩|⟨w,hw,rfl⟩|⟨w,hw,rfl⟩|⟨w,hw,rfl⟩
  · rw [rot_norm ha]
    exact h.bound hw
  · rw [rot_norm hc]
    exact h.bound hw
  · rw [rot_norm hb]
    exact (h.small hmx hw).le.trans (h.bound hx)
  · rw [rot_norm hf]
    exact (h.small hmx hw).le.trans (h.bound hx)

theorem outer_left (hmx : IsMaxOn normSq (shift d P) x) (he : normSq y = normSq x) :
    y ∉ rot b (shift e P) ∧ y ∉ rot f (shift e P) := by
  obtain ⟨_,_,hb,hf⟩ := h.toPairs.units
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [rot_norm hb] at he
    exact (h.small hmx hw).ne he
  · rintro ⟨w,hw,rfl⟩
    rw [rot_norm hf] at he
    exact (h.small hmx hw).ne he

theorem turn (hu : Third u) (hx : x ∈ shift d P) (hmx : IsMaxOn normSq (shift d P) x) :
    u*x ∈ shift d P ∨ -(u*x) ∈ shift d P := by
  have hv := h.toPairs.core.rotate hu (h.plus (rotated _ hx))
  rw [mul_left_comm] at hv
  have hn := h.outer_left hmx ((rot_norm h.aunit _).trans (rot_norm hu.unit x))
  rcases h.toPairs.cover hv with h₁|h₂|h₃|h₄
  · exact Or.inl ((rot_mem (not_zero h.aunit)).mp h₁)
  · apply Or.inr
    apply (rot_mem (neg_ne_zero.mpr (not_zero h.aunit))).mp
    rw [neg_mul_neg]
    exact h₂
  · exact (hn.1 h₃).elim
  · exact (hn.2 h₄).elim

theorem consecutive (hu : Third u) (hx : x ∈ shift d P) (hmx : IsMaxOn normSq (shift d P) x) :
    ∃ y ∈ shift d P, u*y ∈ shift d P ∧ normSq y = normSq x := by
  rcases h.turn hu hx hmx with h₁|h₁
  · exact ⟨x,hx,h₁,rfl⟩
  rcases h.turn hu.square hx hmx with h₂|h₂
  · exact ⟨_,h₂,by rw [← mul_assoc,← pow_succ',hu.cube,one_mul]; exact hx,
      rot_norm hu.square.unit x⟩
  · exact ⟨_,h₁,by rw [mul_neg,← mul_assoc,← pow_two]; exact h₂,
      by rw [normSq_neg,rot_norm hu.unit]⟩

theorem peak : IsMaxOn normSq (shift d P) (1+d) := by
  obtain ⟨x,hx,hmx⟩ := shift_peak h.reg h.corner d
  obtain ⟨y,hy,hy',he⟩ := h.consecutive omega_third hx hmx
  have hh := cone_bound omega_third (cone omega_third h.toPairs.core.sub hy)
    (cone omega_third h.toPairs.core.sub hy')
  rw [he] at hh
  exact fun _ hw => (hmx hw).trans hh

theorem negative (hu : Third u) : -(u*(1+d)) ∈ shift d P ∨ -(u^2*(1+d)) ∈ shift d P := by
  have hx := shifted d h.corner
  rcases h.turn hu hx h.peak with h₁|h₁
  · rcases h.turn hu.square hx h.peak with h₂|h₂
    · exact (no_full_rotation hu (h.small h.peak (shift_across e hx))
        (h.small h.peak (shift_across e h₁)) (h.small h.peak (shift_across e h₂))).elim
    · exact Or.inr h₂
  · exact Or.inl h₁

theorem span (hy : y ∈ P) : normSq (y-1) ≤ 4/3 := by
  have hx := h.bound (shifted d h.corner)
  have hw := h.bound (shifted d hy)
  have hn := normSq_nonneg (y+d+(1+d))
  rw [normSq_add (y+d)] at hn
  rw [show y-1 = y+d-(1+d) by abel,normSq_sub]
  linarith

end Half
end Poly.TriSeven
