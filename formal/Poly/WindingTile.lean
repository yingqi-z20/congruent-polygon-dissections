module

public import Poly.Winding
public import Poly.WindingTileCore

@[expose] public section

/-! Exact tiling certificates by signed edge cancellation. Both
triangulations may have nonmatching edges or extra collinear vertices. -/

noncomputable section
namespace Poly.Winding
open Set Hepta
open scoped Classical

variable {S : Set ℂ} {G I J : Type*} [Fintype G] [Fintype I] [Fintype J]

/-- Equality of the algebraic edge sums determines an exact tiling by
the constituent closed triangles. -/
theorem flat (a b c : I → ℂ) (x y w : J → ℂ)
    (hp : ∀ i, 0 < det (b i - a i) (c i - a i))
    (hq : ∀ j, 0 < det (y j - x j) (w j - x j))
    (ht : Tiling S (fun j => tri (x j) (y j) (w j)))
    (he : ∀ z : ℂ,
      (∑ i, (edge z (a i) (b i) + edge z (b i) (c i) + edge z (c i) (a i))) =
      ∑ j, (edge z (x j) (y j) + edge z (y j) (w j) + edge z (w j) (x j))) :
    Tiling S (fun i => tri (a i) (b i) (c i)) := by
  apply tiling_of_hits (fun i => tri_cell (hp i)) (fun j => tri_cell (hq j)) ht
  have ho (i) := isOpen_good (a i) (b i) (c i)
  have hd := dense_iInter_of_isOpen ho (fun i => dense_good (hp i))
  have hd' := dense_iInter_of_isOpen (fun j => isOpen_good (x j) (y j) (w j))
    (fun j => dense_good (hq j))
  apply (hd.inter_of_isOpen_left hd' (isOpen_iInter_of_finite ho)).mono
  rintro z ⟨h₁,h₂⟩
  have e := he z
  simp_rw [fun i => triangle (hp i) (mem_iInter.mp h₁ i),
    fun j => triangle (hq j) (mem_iInter.mp h₂ j)] at e
  exact e

/-- The complete certificate, with each row grouped into a single piece. -/
theorem tiling (a b c : G → I → ℂ) (x y w : J → ℂ)
    (hp : ∀ g i, 0 < det (b g i - a g i) (c g i - a g i))
    (hq : ∀ j, 0 < det (y j - x j) (w j - x j))
    (ht : Tiling S (fun j => tri (x j) (y j) (w j)))
    (he : ∀ z : ℂ,
      (∑ g, ∑ i, (edge z (a g i) (b g i) + edge z (b g i) (c g i) +
        edge z (c g i) (a g i))) =
      ∑ j, (edge z (x j) (y j) + edge z (y j) (w j) + edge z (w j) (x j))) :
    Tiling S (fun g => ⋃ i, tri (a g i) (b g i) (c g i)) := by
  apply Tiling.group (B := fun g i => tri (a g i) (b g i) (c g i)) _
    (fun g i => (tri_cell (hp g i)).body.closed)
  apply flat (fun gi : G × I => a gi.1 gi.2) (fun gi => b gi.1 gi.2)
    (fun gi => c gi.1 gi.2) x y w (fun gi => hp gi.1 gi.2) hq ht
  intro z
  rw [Fintype.sum_prod_type]
  exact he z

end Poly.Winding
