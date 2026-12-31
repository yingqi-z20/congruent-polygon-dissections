module

public import Poly.DirectSixReduction
public import Poly.DirectSixModular
public import Poly.DirectSixThirty
public import Poly.DirectSixSixty
public import Poly.DirectSixCert

@[expose] public section

/-! Reflection is necessary in a dissection of a regular n-gon into
six congruent polygonal regions when n ≥ 5 is odd and 3 does not divide n.
Every component of each region moves by the same isometry. -/

noncomputable section
namespace Poly.Dissection
open Hepta Complex DirectSix
open scoped ComplexConjugate

variable {n : ℕ} (D : Dissection n 6) (hn : 5≤n) (ho : Odd n) (h3 : ¬3∣n)

include hn ho h3

/-- Even at the level of the placed subsets, there is no realization
by direct motions only. -/
theorem six_no_direct (u : Fin 6 → Circle) (t : Fin 6 → ℂ) :
    ¬ ∀ i, D.part i = shift (t i) (turn (u i) D.P) :=
  reduce_no_direct Series.thirty (Series.sixty Series.no_pair) D hn ho h3 u t

/-- Every realization by signed placement data uses both signs. -/
theorem six_both_signs {g : Fin 6 → Placement} (h : ∀ i, D.part i = (g i).image D.P) :
    (∃ i, (g i).rev = false) ∧ (∃ j, (g j).rev = true) :=
  reduce_both_signs Series.thirty (Series.sixty Series.no_pair) D hn ho h3 h

/-- One of the given isometries preserves orientation and one reverses it. -/
theorem six_both_placements :
    (∃ (i : Fin 6) (u : Circle) (t : ℂ), ∀ z, D.f i z = (u:ℂ) * z + t) ∧
    (∃ (j : Fin 6) (v : Circle) (s : ℂ), ∀ z, D.f j z = (v:ℂ) * conj z + s) :=
  reduce_both_placements Series.thirty (Series.sixty Series.no_pair) D hn ho h3

/-- No orientation-reversing isometry preserves the prototype. -/
theorem six_no_reverse_symmetry (v : Circle) (s : ℂ) :
    shift s (turn v (Hepta.flip D.P)) ≠ D.P :=
  reduce_no_reverse_symmetry Series.thirty (Series.sixty Series.no_pair) D hn ho h3 v s

end Poly.Dissection
