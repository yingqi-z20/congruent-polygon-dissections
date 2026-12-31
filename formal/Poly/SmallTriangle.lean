module

public import Poly.SmallTriangleComponents
public import Poly.Euclidean

@[expose] public section

/-! The 5, 10, 15, 30 constructions of Patrakeev, Garkavy and Guzenko
(Kvantik 2016 no. 5 and 2020 no. 8), and their positive square multiples.
Each part is a finite union of closed congruent right triangles. All
components move together. The first two constructions have two connected
components per closed part. The last two have path-connected closed parts. -/

noncomputable section
namespace Poly
open Set Hepta TriChamber SmallTriangle

theorem triangle_five : Splits 3 5 := five_ten.1.counted.splits
theorem triangle_ten : Splits 3 10 := five_ten.2.counted.splits

theorem triangle_five_admits : Admits 3 5 :=
  (splits_iff_admits (by decide)).mp triangle_five

theorem triangle_ten_admits : Admits 3 10 :=
  (splits_iff_admits (by decide)).mp triangle_ten

variable {k h : ℕ}

/-- Refinement preserves the number of small triangles in each piece. -/
theorem triangle_small_count (hh : 0 < h) (hk : k = 5 ∨ k = 10 ∨ k = 15 ∨ k = 30) :
    WithTriangles (5*h) (k*h^2) (150/k) := by
  rcases hk with rfl|rfl|rfl|rfl
  · exact five_ten.1.counted.mul_square hh
  · exact five_ten.2.counted.mul_square hh
  · exact fifteen_thirty.1.counted.mul_square hh
  · exact fifteen_thirty.2.counted.mul_square hh

theorem triangle_small_square (hh : 0 < h) (hk : k = 5 ∨ k = 10 ∨ k = 15 ∨ k = 30) :
    Splits 3 (k*h^2) := (triangle_small_count hh hk).splits

theorem triangle_small_admits (hh : 0 < h) (hk : k = 5 ∨ k = 10 ∨ k = 15 ∨ k = 30) :
    Admits 3 (k*h^2) := (splits_iff_admits (by decide)).mp (triangle_small_square hh hk)

/-- The large and small prototypes can be chosen compatibly so that
the large one is tiled by two copies of the small one. -/
theorem triangle_small_bisect (hh : 0 < h) (hk : k = 5 ∨ k = 15) :
    ∃ (D : Dissection 3 (k*h^2)) (E : Dissection 3 (2*k*h^2)) (f : Bool → Iso),
      Tiling D.P (fun b => f b '' E.P) := by
  rcases hk with rfl|rfl
  · exact patrakeevGarkavy.cut_square (by decide) (by decide) check_first hh
  · exact guzenko.cut_square (by decide) (by decide) check_second hh

theorem triangle_small_two_components (hh : 0 < h) (hk : k = 5 ∨ k = 10) :
    ∃ D : Dissection 3 (k*h^2), TwoComponents D.P := by
  rcases hk with rfl|rfl
  · exact five_ten.1.two_square Garkavy.whole_separated hh
  · exact five_ten.2.two_square Garkavy.half_separated hh

theorem triangle_small_connected (hh : 0 < h) (hk : k = 15 ∨ k = 30) :
    ∃ D : Dissection 3 (k*h^2), IsPathConnected D.P := by
  rcases hk with rfl|rfl
  · exact fifteen_thirty.1.path_square Guzenko.whole_connected hh
  · exact fifteen_thirty.2.path_square Guzenko.half_connected hh

end Poly
