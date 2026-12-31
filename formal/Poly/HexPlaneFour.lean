module

public import Poly.HexPlaneThree
public import Poly.HexGridRealize

@[expose] public section

/-!
# The alternative sixteen-piece hexagon

The side-four certificate in `hexagon/squares.zh.md` uses a different
hexiamond Q. It consists of a parallelogram below the axis and a triangle
above it. The two convex sets in the definition overlap on a smaller
triangle, making the path connectedness of the interior immediate.
-/

noncomputable section
namespace Poly.HexPlane
open Set HexGrid Hepta

def Q : Set ℂ :=
  (X ⁻¹' Ici 0 ∩ (Y ⁻¹' Ici (-1) ∩ Z ⁻¹' Icc (-1) 0)) ∪
  (X ⁻¹' Ici 0 ∩ (Y ⁻¹' Ici 0 ∩ Z ⁻¹' Ici (-2)))

theorem Q_mem (x y : ℝ) : E (x,y) ∈ Q ↔
    (-1 ≤ y ∧ y ≤ 0 ∧ 0 ≤ x+y ∧ x+y ≤ 1) ∨ (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 2) := by
  simp only [Q,mem_union,mem_inter_iff,mem_preimage,X_E,Y_E,Z_E,mem_Ici,mem_Icc]
  constructor
  · rintro (h | h)
    · rcases le_total y 0 with h' | h'
      · exact .inl ⟨h.2.1,h',by linarith,by linarith⟩
      · exact .inr ⟨h.1,h',by linarith⟩
    · exact .inr ⟨h.1,h.2.1,by linarith⟩
  · rintro (h | h)
    · exact .inl ⟨by linarith,h.1,by linarith,by linarith⟩
    · exact .inr ⟨h.1,h.2.1,by linarith⟩

theorem Q_connected : IsPathConnected (interior Q) := by
  apply union_connected (c := E (1/4,1/4))
  · exact ((convex_Ici _).linear_preimage X.toLinearMap).inter
      (((convex_Ici _).linear_preimage Y.toLinearMap).inter
      ((convex_Icc _ _).linear_preimage Z.toLinearMap))
  · exact ((convex_Ici _).linear_preimage X.toLinearMap).inter
      (((convex_Ici _).linear_preimage Y.toLinearMap).inter
      ((convex_Ici _).linear_preimage Z.toLinearMap))
  all_goals
    norm_num [interior_inter,X.interior_preimage X_surj,Y.interior_preimage Y_surj,
      Z.interior_preimage Z_surj,interior_Ici,interior_Icc]

theorem Q_nonconvex : ¬ Convex ℝ Q := by
  intro h
  have hx : E (2,-1) ∈ Q := by norm_num [Q_mem]
  have hy : E (2,0) ∈ Q := by norm_num [Q_mem]
  have hm := h hx hy (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [← map_smul E,← map_smul E,← map_add] at hm
  norm_num [Q,Prod.ext_iff] at hm

theorem Q_cells : Q = ⋃ j, triangle (alt j) := by
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
  rw [Q_mem,mem_iUnion]
  constructor
  · rintro (h|h)
    · rcases le_total x 1 with hx | hx
      · refine ⟨2,?_⟩
        norm_num [triangle,alt,slab]
        exact ⟨⟨by linarith,hx⟩,⟨h.1,h.2.1⟩,by linarith,by linarith⟩
      · refine ⟨4,?_⟩
        norm_num [triangle,alt,slab]
        exact ⟨⟨hx,by linarith⟩,⟨h.1,h.2.1⟩,by linarith,by linarith⟩
    · rcases le_total x 1 with hx | hx
      · rcases le_total y 1 with hy | hy
        · rcases le_total (x+y) 1 with hs | hs
          · refine ⟨0,?_⟩
            norm_num [triangle,alt,slab]
            exact ⟨⟨h.1,hx⟩,⟨h.2.1,hy⟩,by linarith,by linarith⟩
          · refine ⟨3,?_⟩
            norm_num [triangle,alt,slab]
            exact ⟨⟨h.1,hx⟩,⟨h.2.1,hy⟩,by linarith,by linarith⟩
        · refine ⟨1,?_⟩
          norm_num [triangle,alt,slab]
          exact ⟨⟨h.1,hx⟩,⟨hy,by linarith⟩,by linarith,by linarith⟩
      · refine ⟨5,?_⟩
        norm_num [triangle,alt,slab]
        exact ⟨⟨hx,by linarith⟩,⟨h.2.1,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨j,hj⟩
    fin_cases j <;> norm_num [triangle,alt,slab] at hj
    all_goals
      first
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Q_region : Region Q := by
  let g : Fin 6 → Pose := ![⟨0,0,0⟩,⟨0,0,1⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨0,1,-1⟩,⟨0,1,0⟩]
  have eq : ∀ j, act (g j) (prot 0) = alt j := by decide +kernel
  rw [Q_cells]
  apply region_iUnion
  intro j
  rw [← eq j,← motion_triangle _ (prot_valid 0),HexRigid.triangle_zero]
  exact (region_cell (sector_cell (by decide : 3 ≤ 6) 0)).image _

/-- The literal sixteen motions from the side-four certificate. -/
theorem side_four : Tiling (frame 6 4) (fun i => motion (base4 i) '' Q) := by
  obtain ⟨e,he⟩ := board_four
  have hv : ∀ j, valid (alt j) := by unfold valid; decide +kernel
  simpa only [Nat.cast_ofNat] using
    transport (by decide : 0 < 4) hv Q_cells base4 e he

theorem four_witness : ∃ D : Dissection 6 16, D.P = shrink 4 Q ∧
    IsPathConnected (interior D.P) ∧ ¬ Convex ℝ D.P := by
  have h4 : (0:ℝ) < 4 := by norm_num
  have ht : Tiling (H 4) (fun i => motion (base4 i) '' Q) := by
    have he : H 4 = frame 6 4 := by
      simpa only [Nat.cast_ofNat] using H_frame (by decide : 0 < 4)
    rw [he]
    exact side_four
  obtain ⟨f,hf⟩ := shrink_tiling h4 ht
  rw [shrink_H h4] at hf
  have hc := shrink_connected Q_connected h4
  have hs : Region (shrink 4 Q) := scale_region Q_region (inv_ne_zero (by norm_num))
  refine ⟨⟨_,f,hs,hc.nonempty,hf.cover,hf.apart⟩,rfl,hc,?_⟩
  change ¬ Convex ℝ (shrink 4 Q)
  let u := Homeomorph.mulLeft₀ ((4:ℝ) : ℂ) (by norm_num)
  intro h
  have hu : Convex ℝ (u '' (u.symm '' Q)) := h.linear_image (LinearMap.mulLeft ℝ ((4:ℝ):ℂ))
  rw [show u '' (u.symm '' Q) = Q from u.toEquiv.image_symm_image _] at hu
  exact Q_nonconvex hu

end Poly.HexPlane
