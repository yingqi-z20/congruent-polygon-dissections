module

public import Poly.TriSevenOrbit

@[expose] public section

/-! Two pairs with different offsets. In the absence of a half-turn
both pairs reach the same radius. When only the first pair is a
half-turn, it reaches strictly farther than the second. -/
noncomputable section
namespace Poly.TriSeven
open Set Hepta Complex

variable {m : ℕ} {P V : Set ℂ} {a c b f d e z x y t : ℂ}

def twoPairs (P : Set ℂ) (a c b f d e : ℂ) : Fin 4 → Set ℂ :=
  ![rot a (shift d P),rot c (shift d P),rot b (shift e P),rot f (shift e P)]

structure Pairs (P : Set ℂ) (a c b f d e : ℂ) : Prop where
  reg : Region P
  corner : 1 ∈ P
  tiling : Tiling T (seven P (twoPairs P a c b f d e))
  diff : d ≠ e
  finite : ∃ m : ℕ, 0 < m ∧ ω^m = 1 ∧ a^m = 1 ∧ c^m = 1 ∧ b^m = 1 ∧ f^m = 1

def extra (P : Set ℂ) (a c b f d e : ℂ) := ⋃ i, twoPairs P a c b f d e i

theorem shift_across (e : ℂ) (hz : z ∈ shift d P) : z+(e-d) ∈ shift e P := by
  rw [show z+(e-d) = z-d+e by abel]
  exact shifted _ (shift_mem hz)

theorem shift_peak (hp : Region P) (hc : 1 ∈ P) (d : ℂ) :
    ∃ x ∈ shift d P, IsMaxOn normSq (shift d P) x :=
  (compact (shift_region d hp)).exists_isMaxOn ⟨_,shifted d hc⟩ continuous_normSq.continuousOn

theorem moment_absent (hm : 0 < m) (hp : Region P)
    (hz : ∀ y ∈ P, normSq y < normSq z) (t : ℂ) : moment hm P z t = 0 := by
  apply Finset.sum_eq_zero
  intro g hg
  have hn : g*z ∉ P := fun h => (hz _ h).ne (rot_norm (unit_of hm ((mem_group hm).mp hg)) z)
  rw [mark_absent hp hn,Int.cast_zero,zero_mul]

theorem moment_below (hm : 0 < m) (hp : Region P) (hne : d ≠ e) (hz : z ∈ shift d P)
    (he : ∀ t ≠ 0, moment hm (shift d P) z t = 0) :
    ∃ y ∈ shift e P, normSq z < normSq y := by
  have hs := shift_region d hp
  obtain ⟨t,ht,hh⟩ := mark_of_mem hs hz
  obtain ⟨y,hy,hy'⟩ := moment_raise hm hs hh (he t ht) (sub_ne_zero.mpr hne.symm)
  exact ⟨_,shift_across _ hy,hy'⟩

namespace Pairs
variable (h : Pairs P a c b f d e)
include h

theorem units : ‖a‖ = 1 ∧ ‖c‖ = 1 ∧ ‖b‖ = 1 ∧ ‖f‖ = 1 := by
  obtain ⟨m,hm,_,ha,hc,hb,hf⟩ := h.finite
  exact ⟨unit_of hm ha,unit_of hm hc,unit_of hm hb,unit_of hm hf⟩

theorem regions (i : Fin 4) : Region (twoPairs P a c b f d e i) := by
  obtain ⟨ha,hc,hb,hf⟩ := h.units
  fin_cases i
  · exact rot_region ha (shift_region _ h.reg)
  · exact rot_region hc (shift_region _ h.reg)
  · exact rot_region hb (shift_region _ h.reg)
  · exact rot_region hf (shift_region _ h.reg)

theorem core : Center P (extra P a c b f d e) :=
  center h.reg h.corner h.regions h.tiling

theorem tile : Tiling (extra P a c b f d e) (twoPairs P a c b f d e) :=
  extras_tile h.tiling

theorem cover (hz : z ∈ extra P a c b f d e) :
    z ∈ rot a (shift d P) ∨ z ∈ rot c (shift d P) ∨
      z ∈ rot b (shift e P) ∨ z ∈ rot f (shift e P) := by
  rw [← h.tile.cover] at hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

theorem sum (z : ℂ) (ht : t ≠ 0) :
    mark (rot a (shift d P)) z t + mark (rot c (shift d P)) z t +
      mark (rot b (shift e P)) z t + mark (rot f (shift e P)) z t =
        mark (extra P a c b f d e) z t := by
  have hh := mark_sum h.tile h.regions z ht
  rw [Fin.sum_univ_four] at hh
  exact hh

theorem first : ∃ m : ℕ, ∃ hm : 0 < m, ∀ z t, t ≠ 0 →
    (a+c)*moment hm (shift d P) z t + (b+f)*moment hm (shift e P) z t = 0 := by
  obtain ⟨m,hm,hw,ha,hc,hb,hf⟩ := h.finite
  refine ⟨m,hm,fun z t ht => ?_⟩
  have hh := h.core.zero hm hw z ht
  rw [moment_add hm h.tile h.regions z ht,Fin.sum_univ_four] at hh
  simp only [twoPairs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    moment_rot hm ha,moment_rot hm hc,moment_rot hm hb,moment_rot hm hf] at hh
  linear_combination hh

theorem same_peak (ha : a+c ≠ 0) (hb : b+f ≠ 0)
    (hx : x ∈ shift d P) (hmx : IsMaxOn normSq (shift d P) x)
    (hy : y ∈ shift e P) (hmy : IsMaxOn normSq (shift e P) y) :
    normSq x = normSq y := by
  obtain ⟨m,hm,hs⟩ := h.first
  rcases lt_trichotomy (normSq x) (normSq y) with he|he|he
  · have hz (t : ℂ) (ht : t ≠ 0) : moment hm (shift e P) y t = 0 := by
      have hh := hs y t ht
      rw [moment_absent hm (shift_region d h.reg) (fun _ hw => (hmx hw).trans_lt he),mul_zero,
        zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_left hb
    obtain ⟨w,hw,hn⟩ := moment_below hm h.reg h.diff.symm hy hz
    exact ((hmx hw).not_gt (he.trans hn)).elim
  · exact he
  · have hz (t : ℂ) (ht : t ≠ 0) : moment hm (shift d P) x t = 0 := by
      have hh := hs x t ht
      rw [moment_absent hm (shift_region e h.reg) (fun _ hw => (hmy hw).trans_lt he),mul_zero,
        add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left ha
    obtain ⟨w,hw,hn⟩ := moment_below hm h.reg h.diff hx hz
    exact ((hmy hw).not_gt (he.trans hn)).elim

theorem lower (ha : a+c = 0) (hb : b+f ≠ 0)
    (hmx : IsMaxOn normSq (shift d P) x) (hy : y ∈ shift e P) :
    normSq y < normSq x := by
  obtain ⟨m,hm,hs⟩ := h.first
  have hz (t : ℂ) (ht : t ≠ 0) : moment hm (shift e P) y t = 0 := by
    have hh := hs y t ht
    rw [ha,zero_mul,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left hb
  obtain ⟨w,hw,hn⟩ := moment_below hm h.reg h.diff.symm hy hz
  exact hn.trans_le (hmx hw)

end Pairs
end Poly.TriSeven
