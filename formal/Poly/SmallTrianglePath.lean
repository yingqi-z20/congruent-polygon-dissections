module

public import Poly.SmallTriangleData

@[expose] public section

/-! Guzenko's five-chamber half and ten-chamber whole are path connected
as closed sets. The paths use point contacts. No interior connectivity
claim is needed or made. -/

noncomputable section
namespace Poly.SmallTriangle
open Set Hepta TriChamber

variable {N k t h : ℕ}

theorem Realizes.path_square {P : Set ℂ} (hr : Realizes N k t P)
    (hp : IsPathConnected P) (hh : 0 < h) :
    ∃ D : Dissection 3 (k*h^2), IsPathConnected D.P := by
  obtain ⟨D,_,he,_⟩ := hr
  obtain ⟨E,hE⟩ := triangle_refine_square hh D
  refine ⟨E,?_⟩
  rw [hE,he]
  exact hp.image (continuous_const.mul continuous_id)

local notation "ω" => root 3

theorem tip (a : Label) :
    place 5 a.1 (ω ^ a.2.2.val) ∈ tile 5 a := by
  have h : (1:ℂ) ∈ seed := by
    rw [seed,TriGrid.fundamental_eq]
    exact subset_convexHull ℝ _ (by simp)
  refine ⟨_,⟨1,h,rfl⟩,?_⟩
  simp [Common.sym_apply]

theorem joint (a : Label) : place 5 a.1 0 ∈ tile 5 a := by
  have h : (0:ℂ) ∈ seed := by
    rw [seed,TriGrid.fundamental_eq]
    exact subset_convexHull ℝ _ (by simp)
  refine ⟨_,⟨0,h,rfl⟩,?_⟩
  simp [Common.sym_apply]

namespace Guzenko

def C (j : Fin 5) := tile 5 (guzenko.part j)

private theorem path (j : Fin 5) : IsPathConnected (C j) := by
  have hj := tile_cell (by decide : 0 < 5) (guzenko.part j)
  exact hj.body.convex.isPathConnected (hj.thick.mono interior_subset)

/-- The three chambers with key (false,4,0) meet the other two at
the rightmost base vertex of the tiny upright triangle. -/
private theorem bridge : (C 2 ∩ C 4).Nonempty := by
  refine ⟨_,tip (guzenko.part 2),?_⟩
  have he : place 5 ⟨false,4,0⟩ (ω^2) = place 5 ⟨true,3,0⟩ (ω^0) := by
    norm_num [place,weight,last]
    linear_combination TriChamber.center
  change place 5 ⟨false,4,0⟩ (ω^2) ∈ C 4
  rw [he]
  exact tip (guzenko.part 4)

theorem half_connected : IsPathConnected (guzenko.half 5) := by
  have a : (C 0 ∩ C 1).Nonempty :=
    ⟨_,joint (guzenko.part 0),joint (guzenko.part 1)⟩
  have b : ((C 0 ∪ C 1) ∩ C 2).Nonempty :=
    ⟨_,Or.inl (joint (guzenko.part 0)),joint (guzenko.part 2)⟩
  have c : (C 3 ∩ C 4).Nonempty :=
    ⟨_,joint (guzenko.part 3),joint (guzenko.part 4)⟩
  have he : guzenko.half 5 = (C 0 ∪ C 1 ∪ C 2) ∪ (C 3 ∪ C 4) := by
    change (⋃ j : Fin 5, C j) = _
    ext z
    simp [Fin.exists_fin_succ, or_assoc]
  rw [he]
  obtain ⟨z,hz,hw⟩ := bridge
  exact (((path 0).union (path 1) a).union (path 2) b).union
    ((path 3).union (path 4) c) ⟨z, Or.inr hz, Or.inr hw⟩

theorem whole_connected : IsPathConnected (guzenko.whole 5) := by
  rw [Pattern.whole_eq]
  refine half_connected.union (half_connected.image (guzenko.pair.iso 5).continuous) ?_
  refine ⟨_,mem_iUnion.mpr ⟨3,tip (guzenko.part 3)⟩,?_⟩
  rw [Pattern.half,image_iUnion]
  refine mem_iUnion.mpr ⟨0,?_⟩
  rw [Rigid.image]
  have he : place 5 ⟨true,3,0⟩ (ω^1) = place 5 ⟨false,3,0⟩ (ω^2) := by
    norm_num [place,weight,last]
    linear_combination -TriChamber.center
  change place 5 ⟨true,3,0⟩ (ω^1) ∈ _
  rw [he]
  exact tip (guzenko.pair.act 5 (guzenko.part 0))

end Guzenko
end Poly.SmallTriangle
