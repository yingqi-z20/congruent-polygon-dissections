module

public import Poly.HexStrip

@[expose] public section

/-! The boundary of a band has precisely the six segments in the construction. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Set

variable (E : (ℝ × ℝ) ≃L[ℝ] ℂ)

private theorem horizontal {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    (fun x => bend E (x,y)) '' Icc a b =
    segment ℝ (E (a - min y 0,y)) (E (b - min y 0,y)) := by
  rw [← segment_eq_Icc hab, segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
  apply image_congr
  intro t _
  simp only [bend_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    ← map_sub, ← map_smul E, ← map_add]
  congr 1
  ext <;> simp
  ring

private theorem vertical_lower (x : ℝ) :
    (fun y => bend E (x,y)) '' Icc (-1) 0 =
    segment ℝ (E (x + 1,-1)) (E (x,0)) := by
  rw [← segment_eq_Icc (show (-1:ℝ) ≤ 0 by norm_num), segment_eq_image_lineMap,
      segment_eq_image_lineMap, image_image]
  apply image_congr
  intro t ht
  have h : (AffineMap.lineMap (-1 : ℝ) 0) t ≤ 0 := by
    simp [AffineMap.lineMap_apply]
    linarith [ht.2]
  rw [bend_apply, min_eq_left h]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← map_sub,
    ← map_smul E, ← map_add]
  congr 1
  ext <;> simp
  ring

private theorem vertical_upper (x : ℝ) :
    (fun y => bend E (x,y)) '' Icc 0 2 =
    segment ℝ (E (x,0)) (E (x,2)) := by
  rw [← segment_eq_Icc (show (0:ℝ) ≤ 2 by norm_num), segment_eq_image_lineMap,
      segment_eq_image_lineMap, image_image]
  apply image_congr
  intro t ht
  have h : 0 ≤ (AffineMap.lineMap (0 : ℝ) 2) t := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    linarith [ht.1]
  rw [bend_apply, min_eq_right h]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← map_sub,
    ← map_smul E, ← map_add]
  congr 1
  ext <;> simp

private theorem vertical (x : ℝ) :
    (fun y => bend E (x,y)) '' Icc (-1) 2 =
    segment ℝ (E (x + 1,-1)) (E (x,0)) ∪ segment ℝ (E (x,0)) (E (x,2)) := by
  rw [← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) (show (0:ℝ) ≤ 2 by norm_num),
    image_union, vertical_lower, vertical_upper]

/-- The six boundary segments are listed in cyclic order. The seam at y = 0
is internal except for its two endpoints. -/
theorem frontier_band {a b : ℝ} (hab : a < b) :
    frontier (band E a b) =
      segment ℝ (E (a,0)) (E (a+1,-1)) ∪
      segment ℝ (E (a+1,-1)) (E (b+1,-1)) ∪
      segment ℝ (E (b+1,-1)) (E (b,0)) ∪
      segment ℝ (E (b,0)) (E (b,2)) ∪
      segment ℝ (E (b,2)) (E (a,2)) ∪
      segment ℝ (E (a,2)) (E (a,0)) := by
  rw [band, ← Homeomorph.image_frontier, frontier_prod_eq, closure_Icc, closure_Icc,
    frontier_Icc hab.le, frontier_Icc (by norm_num),
    prod_insert, prod_singleton, insert_prod, singleton_prod]
  simp only [image_union, image_image, horizontal E hab.le, vertical E,
    min_eq_left (show (-1:ℝ) ≤ 0 by norm_num), min_eq_right (show (0:ℝ) ≤ 2 by norm_num),
    sub_neg_eq_add, sub_zero]
  rw [segment_symm ℝ (E (a,0)) (E (a+1,-1)),
    segment_symm ℝ (E (b,2)) (E (a,2)), segment_symm ℝ (E (a,2)) (E (a,0))]
  ext z
  simp only [mem_union]
  tauto

end Poly.HexStrip
