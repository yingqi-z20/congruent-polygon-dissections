module

public import Poly.HalfOddCover

@[expose] public section

/-! The score has one contribution for the horizontal base, one for
the vertical half-edge, and one for each full upper edge. -/
noncomputable section
namespace Poly.HalfOdd
open Set Hepta Complex TriGrid
variable {m : ℕ}

private theorem merge_base (hm : 0 < m) (W : Weight) :
    sideScore W (foot m) 0 + sideScore W 0 1 = sideScore W (foot m) 1 := by
  have h₁ : (0:ℂ) = foot m + (-(vertex m m).re) • (1:ℂ) := by
    simp [foot,real_smul]
  have h₂ : (1:ℂ) = 0 + (1:ℝ) • (1:ℂ) := by simp
  rw [sideScore_value W norm_one (neg_ne_zero.mpr (vertex_left hm).ne) h₁,
      sideScore_value W norm_one one_ne_zero h₂,
      sideScore_value W norm_one (width_pos hm).ne' (base_eq m)]
  abel

theorem score_upper (hm : 0 < m) (W : Weight) :
    score W (upper (2*m+1)) =
      sideScore W (foot m) 1 - sideScore W (foot m) (vertex m m) +
      ∑ j ∈ Finset.range m, sideScore W (vertex m j) (vertex m (j+1)) := by
  let f (j : ℕ) := sideScore W 0 (vertex m j)
  have he (j : Fin m) : score W (part (some j)) =
      (f j.val - f (j.val+1)) + sideScore W (vertex m j.val) (vertex m (j.val+1)) := by
    have hh := score_triangle W (a := 0) (b := vertex m j.val) (c := vertex m (j.val+1))
      (part_cell hm (some j)).body (sec_ccw hm j.val)
    rw [sideScore_reverse W 0 (vertex m (j.val+1))] at hh
    unfold f
    exact hh.trans (by abel)
  have h₀ : score W (part (m := m) none) =
      f m - sideScore W (foot m) (vertex m m) + sideScore W (foot m) 0 := by
    have hh := score_triangle W (a := 0) (b := vertex m m) (c := foot m)
      (part_cell hm none).body (cap_ccw hm)
    rw [sideScore_reverse W (foot m) (vertex m m)] at hh
    exact hh.trans (by unfold f; abel)
  rw [score_sum (upper_tiling hm) (fun i => region_cell (part_cell hm i)), Fintype.sum_option,h₀]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)),
    Finset.sum_range_sub',Fin.sum_univ_eq_sum_range (fun j =>
      sideScore W (vertex m j) (vertex m (j+1))),← merge_base hm W]
  unfold f
  rw [vertex_zero]
  abel

end Poly.HalfOdd
