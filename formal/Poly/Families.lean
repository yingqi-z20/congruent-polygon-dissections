module

public import Poly.Boards
public import Poly.BoardsTri
public import Poly.OddHalf
public import Poly.Euclidean
public import Poly.HexPlaneThree
public import Poly.Triangle
public import Poly.Touch

@[expose] public section

/-! Combine the different constructions without imposing assumptions on
the induced orientations, locations of components, or connecting edges. -/

namespace Poly
variable {n k d : ℕ}

/-- The ratio 3/2 works both for odd d (using no reflections) and for
even d (the three-cell construction). -/
theorem splits_two_three (hd : 2 ≤ d) : Splits (2*d) (3*d) := by
  rcases Nat.even_or_odd d with ⟨a,e⟩|ho
  · rw [show 2*d = 4*a by omega,show 3*d = 6*a by omega]
    exact splits_four_six a (by omega)
  · exact odd_half (by obtain ⟨r,h⟩ := ho; omega) ho

theorem even_ratios (hn : 4 ≤ n) (he : Even n)
    (h : 2*k = 3*n ∨ 3*k = 5*n ∨ k = 3*n) : Splits n k := by
  obtain ⟨d,hd⟩ := he
  rcases h with h|h|h
  · rw [show n = 2*d by omega,show k = 3*d by omega]
    exact splits_two_three (by omega)
  · let a := n/6
    rw [show n = 6*a by unfold a; omega,show k = 10*a by unfold a; omega]
    exact splits_six_ten a (by omega)
  · rw [show n = 2*d by omega,show k = 6*d by omega]
    exact splits_two_six d (by omega)

theorem even_ratios_admits (hn : 4 ≤ n) (he : Even n)
    (h : 2*k = 3*n ∨ 3*k = 5*n ∨ k = 3*n) : Admits n k :=
  (splits_iff_admits (by omega)).mp (even_ratios hn he h)

end Poly
