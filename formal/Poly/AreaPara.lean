module

public import Poly.AreaParallel

@[expose] public section

/-! The four sides of a parallelogram contribute its volume with the
normalization 8i. -/

noncomputable section
namespace Poly.Area
open Set Hepta Complex MeasureTheory Function HexStrip Diam

variable {u v d : ℂ}

private theorem component (hu : u ≠ 0) (hv : 0 < height u v) (hd : d ≠ 0)
    (f : ℂ →+ ℝ) :
    f (sliceArea d (para 0 u v)) =
      if height d u = 0 ∨ height d v = 0 then f (wedge u v) else 0 := by
  have hp := cell_region (para_cell 0 hu hv.ne')
  have he : f (sliceArea d (para 0 u v)) = flux (para 0 u v) d (fun z => f (areaWeight d z)) := by
    rw [sliceArea,ev,map_finsum f (finite_ev hp hd _),flux]
    simp only [map_zsmul]
  rw [he,flux_para hu hv.ne' hd]
  split
  · rename_i h
    simp only [one_mul,zero_add,← map_sub]
    split
    · rename_i h'
      rw [one_mul,weight_along hd (by rw [h',map_zero]),
        weight_along hd (by rw [map_add,h',zero_add]),wedge_zero_left,
        wedge_add_right,wedge_self,add_zero,wedge_swap v u,sub_neg_eq_add,zero_add]
    · rename_i h'
      have hh := h.resolve_left h'
      have he' : areaWeight d u - areaWeight d 0 -
          (areaWeight d (u+v)-areaWeight d v) = -wedge u v := by
        have h₁ := weight_along (a := u) (b := u+v) hd (by rw [map_add,hh,add_zero])
        have h₂ := weight_along (a := 0) (b := v) hd (by rw [hh,map_zero])
        rw [wedge_add_right,wedge_self,zero_add] at h₁
        rw [wedge_zero_left] at h₂
        linear_combination -h₁ + h₂
      rw [he',map_neg,neg_one_mul,neg_neg]
  · rfl

private theorem slice_para (hu : u ≠ 0) (hv : 0 < height u v) (hd : d ≠ 0)
    (y : Circle) :
    sliceArea ((y:ℂ)*d) (para 0 u v) =
      contribution u d (wedge u v) y + contribution v d (wedge u v) y := by
  have hy := mul_ne_zero (Circle.coe_ne_zero y) hd
  have h (f : ℂ →+ ℝ) : f (sliceArea ((y:ℂ)*d) (para 0 u v)) =
      f (contribution u d (wedge u v) y + contribution v d (wedge u v) y) := by
    rw [component hu hv hy,contribution,contribution]
    by_cases hx : height ((y:ℂ)*d) u = 0
    · simp [hx,height_independent hy hu hv.ne' hx]
    by_cases hz : height ((y:ℂ)*d) v = 0 <;> simp [hx,hz]
  exact Complex.ext (h reAddGroupHom) (h imAddGroupHom)

private theorem positive_para (hd : d ≠ 0) (hu : u ≠ 0) (hv : 0 < height u v) :
    totalArea d (para 0 u v) = 8*I*(volume.real (para 0 u v):ℂ) := by
  have hv' : v ≠ 0 := by intro h; simp [h] at hv
  obtain ⟨hf,he⟩ := contribution_sum hd hu (wedge u v)
  obtain ⟨hf',he'⟩ := contribution_sum hd hv' (wedge u v)
  have hx : 0 < det u v := by
    rw [height_eq_det] at hv
    exact (div_pos_iff_of_pos_right (normSq_pos.mpr hu)).mp hv
  unfold totalArea
  simp_rw [slice_para hu hv hd]
  rw [finsum_add_distrib hf hf',he,he',wedge_eq,para_volume,abs_of_pos hx]
  ring

theorem para_area (hd : d ≠ 0) (hu : u ≠ 0) (hv : height u v ≠ 0) :
    totalArea d (para 0 u v) = 8*I*(volume.real (para 0 u v):ℂ) := by
  rcases lt_or_gt_of_ne hv with h | h
  · have hv' : v ≠ 0 := by intro e; simp [e] at h
    have he : height (-v) u < 0 := swap_div (show 0 < height u (-v) by
      rw [map_neg]; exact neg_pos.mpr h)
    rw [height_neg,neg_neg_iff_pos] at he
    rw [para_swap]
    exact positive_para hd hv' he
  · exact positive_para hd hu h

end Poly.Area
