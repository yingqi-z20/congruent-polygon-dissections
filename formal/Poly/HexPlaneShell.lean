module

public import Poly.HexPlane

@[expose] public section

/-!
# Closed hexagonal shells

A cell label which is outside the smaller board cannot meet its interior.
Conversely, omitting the shell cells leaves an open neighbourhood in the
smaller board at every point not already covered. This also takes care of
all boundary points of the hole.
-/

noncomputable section
namespace Poly.HexPlane
open Set Hepta HexGrid HexStrip

def annulus (n : ℕ) : Set ℂ := H ((n:ℝ)+3) \ interior (H n)

private theorem inner_subset (n : ℕ) : H n ⊆ interior (H (↑(n+3 : ℕ))) := by
  intro z hz
  rw [H_interior]
  simp only [H, mem_inter_iff, mem_preimage, mem_Icc, mem_Ioo] at hz ⊢
  push_cast
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem shell_cells (n : ℕ) :
    Tiling (annulus n)
      (fun p : {p : Site // board (n+3) p ∧ ¬ board n p} => triangle p.val) := by
  rw [annulus, ← Nat.cast_ofNat (R := ℝ) (n := 3), ← Nat.cast_add]
  let B := {p : Site | board (n+3) p ∧ ¬ board n p}
  have hf : B.Finite := (board_finite _).subset fun _ hp => hp.1
  let _ := hf.to_subtype
  let T := ⋃ p : B, triangle p.val
  have full := triangular_tiling (n+3) (by omega)
  have closed : IsClosed T := isClosed_iUnion_of_finite fun _ => triangle_closed _
  have hs : H (↑(n+3 : ℕ)) ∩ Tᶜ ⊆ H n := by
    rintro z ⟨hz,hz'⟩
    rw [← full.cover] at hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    by_cases h : board n p.val
    · exact triangle_subset h hp
    · exact (hz' (mem_iUnion.mpr ⟨⟨p.val,p.property,h⟩,hp⟩)).elim
  constructor
  · apply Subset.antisymm
    · apply iUnion_subset
      intro p z hz
      exact ⟨triangle_subset p.property.1 hz, fun h =>
        p.property.2 (triangle_board p.property.1.1 hz h)⟩
    · rintro z ⟨hz,hn⟩
      by_contra h
      apply hn
      exact interior_maximal (show interior (H (↑(n+3 : ℕ))) ∩ Tᶜ ⊆ H n from
        fun _ hw => hs ⟨interior_subset hw.1,hw.2⟩)
        (isOpen_interior.inter closed.isOpen_compl) ⟨inner_subset n (hs ⟨hz,h⟩), h⟩
  · intro p q hpq
    exact disjoint_left.mpr fun _ hp hq => hpq (Subtype.ext
      (triangle_unique p.property.1.1 q.property.1.1 hp hq))

/-- Exactly the placements A–E and their cyclic rotations from the shell table. -/
theorem shell_tiling (n : ℕ) :
    Tiling (annulus n) (fun i : Shell n => motion (shell n i) '' P E) := by
  obtain ⟨e,he⟩ := shell_exact n
  have eq (i : Shell n) :
      motion (shell n i) '' P E = ⋃ j, triangle (e (i,j)).val := by
    rw [prototype_eq, image_iUnion]
    apply iUnion_congr
    intro j
    rw [he, motion_triangle _ (prot_valid j)]
  simp_rw [eq]
  exact Tiling.group (B := fun i j => triangle (e (i,j)).val) ((shell_cells n).reindex e)
    (fun _ _ => triangle_closed _)

theorem shell_count (n : ℕ) : ∃ f : Fin (6*n+9) → Iso,
    Tiling (annulus n) (fun i => f i '' P E) := by
  let e := (Fintype.equivFinOfCardEq (shell_size n)).symm
  exact ⟨fun i => motion (shell n (e i)),(shell_tiling n).reindex e⟩

end Poly.HexPlane
