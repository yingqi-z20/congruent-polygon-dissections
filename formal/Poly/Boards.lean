module

public import Poly.BoardsMotion

@[expose] public section

/-! The five-cell construction from `octagon/sector/README.md`.
Every regular 6a-gon has 10a congruent pieces, each made of precisely
270 nondegenerate closed triangles with pairwise disjoint interiors.
A single placement moves every component of a piece together. -/

noncomputable section
namespace Poly
open Set Hepta

namespace Boards
variable {a : ℕ}

/-- All small image triangles, indexed by placement and prototype fragment. -/
theorem fine_tiling (ha : 0 < a) : Tiling (frame (6*a) 1)
    (fun u : Move a × Fragment => motion u.1 '' fragment a u.2) := by
  have h := (grid_tiling (sides_ge ha)).reindex (Equiv.ofBijective _ (address_bijective ha))
  have e : (fun u : Move a × Fragment => motion u.1 '' fragment a u.2) =
      (fun u => atom (sides_ge ha) (address ha u).1 (address ha u).2) := by
    funext u
    exact motion_fragment ha _ _
  rw [e]
  exact h

/-- The prototype is a fixed union, independent of any placement. -/
def prototype (a : ℕ) : Set ℂ := ⋃ f, fragment a f

theorem prototype_tiling (ha : 0 < a) : Tiling (prototype a) (fragment a) := by
  refine ⟨rfl, ?_⟩
  intro f g h
  let m : Move a := .inl ⟨0, by omega⟩
  have hh := (fine_tiling ha).apart (show (m,f) ≠ (m,g) from fun e => h (congrArg Prod.snd e))
  change Disjoint (interior (motion m '' fragment a f)) (interior (motion m '' fragment a g)) at hh
  rwa [← iso_int, ← iso_int, disjoint_image_iff (motion m).injective] at hh

theorem prototype_triangles (ha : 0 < a) :
    ∃ C : Fin 270 → Set ℂ, Tiling (prototype a) C ∧
      ∀ i, (interior (C i)).Nonempty ∧ ∃ x y z : ℂ, C i = convexHull ℝ {x,y,z} := by
  let e := (Fintype.equivFinOfCardEq fragment_count).symm
  exact ⟨_, (prototype_tiling ha).reindex e, fun i =>
    ⟨(fragment_cell ha (e i)).thick, fragment_triangle ha (e i)⟩⟩

theorem coarse_tiling (ha : 0 < a) :
    Tiling (frame (6*a) 1) (fun m : Move a => motion m '' prototype a) := by
  simp_rw [prototype, image_iUnion]
  exact Tiling.group (B := fun m f => motion m '' fragment a f) (fine_tiling ha)
    (fun m f => ((region_cell (fragment_cell ha f)).image (motion m)).closed)

/-- The actual dissection, retaining the triangle description of the prototype. -/
def dissection (ha : 0 < a) : Dissection (6*a) (10*a) :=
  let e := (Fintype.equivFinOfCardEq (move_count a)).symm
  { P := prototype a
    f := fun i => motion (e i)
    shape := region_iUnion fun f => region_cell (fragment_cell ha f)
    thick := (fragment_cell ha (0,0)).thick.mono (interior_mono (subset_iUnion (fragment a) (0,0)))
    cover := ((coarse_tiling ha).reindex e).cover
    apart := ((coarse_tiling ha).reindex e).apart }

end Boards

/-- The five-cell construction works for every positive multiplier. -/
theorem splits_six_ten (a : ℕ) (ha : 0 < a) : Splits (6*a) (10*a) :=
  ⟨Boards.dissection ha⟩

theorem splits_six_ten_triangles (a : ℕ) (ha : 0 < a) :
    ∃ (D : Dissection (6*a) (10*a)) (C : Fin 270 → Set ℂ), Tiling D.P C ∧
      ∀ i, (interior (C i)).Nonempty ∧ ∃ x y z : ℂ, C i = convexHull ℝ {x,y,z} :=
  ⟨Boards.dissection ha, Boards.prototype_triangles ha⟩

end Poly
