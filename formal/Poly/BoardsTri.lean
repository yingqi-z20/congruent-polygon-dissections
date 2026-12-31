module

public import Poly.BoardsTriMotion

@[expose] public section

/-! The two L-tromino constructions of 4454aa, used in
`even6/sector/README.md`. Source for the geometry and placement families:
https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md

The proof uses independent packings of the two boards. Each is checked
by the kernel. Stride 1 gives 3N copies for an even N-gon. Stride 2
gives 3N/2 copies when N is divisible by 4. -/

noncomputable section
namespace Poly
open Set Hepta

namespace TriBoards
variable {a d : ℕ}

theorem grid_tiling {n : ℕ} (hn : 3 ≤ n) :
    Tiling (frame n 1) (fun p : Fin n × Label => atom hn p.1 p.2) :=
  Boards.Mesh.grid_tiling 9 _ packed hn

private def identityMove (hn : 3 ≤ d*(2*a)) : Move a :=
  (0, ⟨0, by
    have : a ≠ 0 := by rintro rfl; simp at hn
    omega⟩)

theorem fragment_atom (hn : 3 ≤ d*(2*a)) (f : Fragment d) :
    ∃ (i : Fin (d*(2*a))) (g : Label), fragment a f = atom hn i g := by
  let m := identityMove hn
  refine ⟨(address hn (m,f)).1, (address hn (m,f)).2, ?_⟩
  rw [← motion_fragment]
  have h : ⇑(motion d m) = id := by funext z; simp [m, identityMove, motion]; rfl
  rw [h, image_id]

theorem fragment_cell (hn : 3 ≤ d*(2*a)) (f : Fragment d) : Cell (fragment a f) := by
  obtain ⟨i, g, h⟩ := fragment_atom hn f
  rw [h]
  exact Boards.Mesh.tile_cell 9 hn _ _ _

theorem fragment_triangle (hn : 3 ≤ d*(2*a)) (f : Fragment d) :
    ∃ x y z : ℂ, fragment a f = convexHull ℝ {x,y,z} := by
  obtain ⟨i, g, h⟩ := fragment_atom hn f
  rw [h, atom, Boards.Mesh.tile_triangle, image_insert_eq, image_insert_eq, image_singleton]
  exact ⟨_, _, _, rfl⟩

theorem fine_tiling (hd : d = 1 ∨ d = 2) (hn : 3 ≤ d*(2*a)) :
    Tiling (frame (d*(2*a)) 1)
      (fun u : Move a × Fragment d => motion d u.1 '' fragment a u.2) := by
  have h := (grid_tiling hn).reindex (Equiv.ofBijective _ (address_bijective hd hn))
  have e : (fun u : Move a × Fragment d => motion d u.1 '' fragment a u.2) =
      (fun u => atom hn (address hn u).1 (address hn u).2) := by
    funext u
    exact motion_fragment hn _ _
  rw [e]
  exact h

def prototype (d a : ℕ) : Set ℂ := ⋃ f : Fragment d, fragment a f

theorem prototype_tiling (hd : d = 1 ∨ d = 2) (hn : 3 ≤ d*(2*a)) :
    Tiling (prototype d a) (fun f : Fragment d => fragment a f) := by
  refine ⟨rfl, ?_⟩
  intro f g h
  let m := identityMove hn
  have hh := (fine_tiling hd hn).apart (show (m,f) ≠ (m,g) from fun e => h (congrArg Prod.snd e))
  change Disjoint (interior (motion d m '' fragment a f))
    (interior (motion d m '' fragment a g)) at hh
  rwa [← iso_int, ← iso_int, disjoint_image_iff (motion d m).injective] at hh

theorem coarse_tiling (hd : d = 1 ∨ d = 2) (hn : 3 ≤ d*(2*a)) :
    Tiling (frame (d*(2*a)) 1) (fun m : Move a => motion d m '' prototype d a) := by
  simp_rw [prototype, image_iUnion]
  exact Tiling.group (B := fun (m : Move a) (f : Fragment d) => motion d m '' fragment a f)
    (fine_tiling hd hn) (fun m f => ((region_cell (fragment_cell hn f)).image (motion d m)).closed)

def dissection (hd : d = 1 ∨ d = 2) (hn : 3 ≤ d*(2*a)) : Dissection (d*(2*a)) (6*a) :=
  let e := (Fintype.equivFinOfCardEq (move_count a)).symm
  let f : Fragment d := (⟨0, by omega⟩, 0, false)
  { P := prototype d a
    f := fun i => motion d (e i)
    shape := region_iUnion fun u => region_cell (fragment_cell hn u)
    thick := (fragment_cell hn f).thick.mono (interior_mono (subset_iUnion (fragment a) f))
    cover := ((coarse_tiling hd hn).reindex e).cover
    apart := ((coarse_tiling hd hn).reindex e).apart }

theorem explicit_triangles (hd : d = 1 ∨ d = 2) (hn : 3 ≤ d*(2*a)) :
    ∃ C : Fin (54*d) → Set ℂ, Tiling (dissection hd hn).P C ∧
      ∀ i, (interior (C i)).Nonempty ∧ ∃ x y z : ℂ, C i = convexHull ℝ {x,y,z} := by
  let e := (Fintype.equivFinOfCardEq (fragment_count d)).symm
  exact ⟨_, (prototype_tiling hd hn).reindex e, fun i =>
    ⟨(fragment_cell hn (e i)).thick, fragment_triangle hn (e i)⟩⟩

end TriBoards

/-- 4454aa's stride-two family, with 108 small triangles per copy. -/
theorem splits_four_six (a : ℕ) (ha : 0 < a) : Splits (4*a) (6*a) := by
  rw [show 4*a = 2*(2*a) by omega]
  exact ⟨TriBoards.dissection (d := 2) (Or.inr rfl) (by omega)⟩

/-- 4454aa's stride-one family, with 54 small triangles per copy. -/
theorem splits_two_six (a : ℕ) (ha : 2 ≤ a) : Splits (2*a) (6*a) := by
  rw [show 2*a = 1*(2*a) by omega]
  exact ⟨TriBoards.dissection (d := 1) (Or.inl rfl) (by omega)⟩

theorem splits_four_six_triangles (a : ℕ) (ha : 0 < a) :
    ∃ (D : Dissection (4*a) (6*a)) (C : Fin 108 → Set ℂ), Tiling D.P C ∧
      ∀ i, (interior (C i)).Nonempty ∧ ∃ x y z : ℂ, C i = convexHull ℝ {x,y,z} := by
  rw [show 4*a = 2*(2*a) by omega]
  exact ⟨_, TriBoards.explicit_triangles (d := 2) (Or.inr rfl) (by omega)⟩

theorem splits_two_six_triangles (a : ℕ) (ha : 2 ≤ a) :
    ∃ (D : Dissection (2*a) (6*a)) (C : Fin 54 → Set ℂ), Tiling D.P C ∧
      ∀ i, (interior (C i)).Nonempty ∧ ∃ x y z : ℂ, C i = convexHull ℝ {x,y,z} := by
  rw [show 2*a = 1*(2*a) by omega]
  exact ⟨_, TriBoards.explicit_triangles (d := 1) (Or.inl rfl) (by omega)⟩

end Poly
