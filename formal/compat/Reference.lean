import Poly.Euclidean
import RegularPolygon.Three
import RegularPolygon.Four
import RegularPolygon.Positive
import EvenAngles.Main29

/-!
# Interfaces to verified results in dtq1997/polygon-dissection

Optional check against commit 51e37d4f95f75b447ff54b240c59d65d2dcc4f17.
This file is outside the Poly import graph. Each theorem below uses
an upstream proof and makes no independent claim of attribution.
-/

namespace Poly.Reference
open Hepta RegularDissection.EvenAngles

variable {n k : ℕ}

theorem same_model : Admits n k ↔ RegularPolygon.CanDivide (OddFour.polygon n) k :=
  Iff.rfl

theorem three (hn : 3 ≤ n) : Splits n 3 ↔ n = 4 ∨ 3 ∣ n :=
  (splits_iff_admits (by omega : 0 < n)).trans (regularPolygon_three_congruent_dissection_iff n hn)

theorem four (hn : 3 ≤ n) : Splits n 4 :=
  (splits_iff_admits (by omega : 0 < n)).mpr (regularPolygon_four_congruent_dissection n hn)

theorem divides_four_sides (hn : 3 ≤ n) (hk : 2 ≤ k) (h : k ∣ 4*n) : Splits n k :=
  (splits_iff_admits (by omega : 0 < n)).mpr (RegularPolygon.divides_four_sides hn hk h)

theorem sides_divide_twice (hn : 3 ≤ n) (hk : 2 ≤ k) (h : n ∣ 2*k) : Splits n k :=
  (splits_iff_admits (by omega : 0 < n)).mpr (RegularPolygon.sides_divide_twice hn hk h)

theorem six_ten (t : ℕ) (ht : 0 < t) : Splits (6*t) (10*t) :=
  (splits_iff_admits (by omega : 0 < 6*t)).mpr (RegularPolygon.six_ten t ht)

theorem six_sixteen (t : ℕ) (ht : 0 < t) : Splits (6*t) (16*t) :=
  (splits_iff_admits (by omega : 0 < 6*t)).mpr (RegularPolygon.six_sixteen t ht)

theorem square (hk : 0 < k) : Splits 4 k :=
  (splits_iff_admits (by decide : 0 < 4)).mpr (RegularPolygon.square_all hk)

theorem hexagon (hk : 2 ≤ k)
    (h : 2 ∣ k ∨ 3 ∣ k ∨ k = 5 ∨ k = 7 ∨ ∃ p, 2 ≤ p ∧ p^2 ∣ k) : Splits 6 k :=
  (splits_iff_admits (by decide : 0 < 6)).mpr (RegularPolygon.hex_known hk h)

theorem angle_bound {P : Set Plane} {f : Fin k → Plane ≃ᵢ Plane} (h : Cuts n P f)
    (hn : 5 ≤ n) (ho : Odd n) (hk : 6 ≤ k) (he : Even k) :
    angleRank f ≤ k/2 - 2 := by
  have hT : IsRegular (polygon n) n := by
    refine ⟨1,one_pos,IsometryEquiv.refl _,?_⟩
    simp only [one_smul]
    exact (Set.image_id (OddFour.polygon n)).symm
  exact angleRank_le hT h hn ho hk he

#print axioms same_model
#print axioms three
#print axioms four
#print axioms divides_four_sides
#print axioms sides_divide_twice
#print axioms six_ten
#print axioms six_sixteen
#print axioms square
#print axioms hexagon
#print axioms angle_bound

end Poly.Reference
