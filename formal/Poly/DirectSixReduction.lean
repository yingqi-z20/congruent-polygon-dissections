module

public import Poly.DirectSixSigns
public import Poly.DirectSixRootsExceptional
public import Poly.DirectSixRootsTriangle

@[expose] public section

/-! The geometric and cyclotomic reduction with the two remaining
rank estimates as explicit hypotheses. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Complex
open scoped ComplexConjugate

variable {n : ℕ} (c30 : Case30) (c60 : Case60)
  (D : Dissection n 6) (hn : 5≤n) (ho : Odd n) (h3 : ¬3∣n)

include c30 c60 hn ho h3

theorem reduce_no_direct (u : Fin 6 → Circle) (t : Fin 6 → ℂ) :
    ¬ ∀ i, D.part i = shift (t i) (turn (u i) D.P) :=
  no_direct (exceptional ho h3) odd_triangles c30 c60 D hn ho h3 u t

theorem reduce_both_signs {g : Fin 6 → Placement} (h : ∀ i, D.part i = (g i).image D.P) :
    (∃ i, (g i).rev = false) ∧ (∃ j, (g j).rev = true) :=
  both_signs (exceptional ho h3) odd_triangles c30 c60 D hn ho h3 h

theorem reduce_both_placements :
    (∃ (i : Fin 6) (u : Circle) (t : ℂ), ∀ z, D.f i z = (u:ℂ) * z + t) ∧
    (∃ (j : Fin 6) (v : Circle) (s : ℂ), ∀ z, D.f j z = (v:ℂ) * conj z + s) :=
  both_placements (exceptional ho h3) odd_triangles c30 c60 D hn ho h3

theorem reduce_no_reverse_symmetry (v : Circle) (s : ℂ) :
    shift s (turn v (Hepta.flip D.P)) ≠ D.P :=
  no_reverse_symmetry (exceptional ho h3) odd_triangles c30 c60 D hn ho h3 v s

end Poly.DirectSix
