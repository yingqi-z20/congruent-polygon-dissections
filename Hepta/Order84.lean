module
public import Hepta.ScaledOrbit

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

/-- Every singular block unaccounted for by a vanishing signed triple
has a frequency order dividing 84, with no size condition on the full group. -/
theorem order84 (hs : F.D.Sing j) (ha : ¬F.D.agrees j) :
    atOrder F.m j ∣ 84 := by
  rcases F.tame hs with hd|hd
  · let n := atOrder F.m j
    let l := Nat.lcm n 42
    have hn : n ∣ l := Nat.dvd_lcm_left _ _
    have hm : 42 ∣ l := Nat.dvd_lcm_right _ _
    apply hn.trans
    apply IndexBound.two (Nat.lcm_pos (at_pos F.mpos _) (by decide)) hm
    intro x y hx hy hc hc'
    by_cases ex : x ≡ 1 [MOD n]
    · exact .inl (Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨ex,hc⟩)
    by_cases ey : y ≡ 1 [MOD n]
    · exact .inr (.inl (Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨ey,hc'⟩))
    right;right
    apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
    refine ⟨F.same_index (j:=j) ?_,hc.trans hc'.symm⟩
    intro i
    apply Circle.ext
    simp only [Circle.coe_pow]
    exact (F.orbit hs ha hd (hx.coprime_dvd_right hn) hc ex i).trans
        (F.orbit hs ha hd (hy.coprime_dvd_right hn) hc' ey i).symm
  exact ((at_dvd F.mpos).mpr hd).trans (by decide)

theorem spectrum (hs : F.D.Sing j) : F.h ∣ j*6 ∨ F.m ∣ j*84 := by
  by_cases ha : F.D.agrees j
  · exact .inl (F.six ha)
  exact .inr ((at_dvd F.mpos).mp (F.order84 hs ha))

end Hepta.Mirror.Frame

