module

public import Poly.HexStripCoordinates
public import Poly.HexPlaneTip
public import Poly.Tiling

@[expose] public section

/-! Additivity of the weighted boundary jumps for a parallelogram tiling.
A quadratic test detects exactly the edge directions which occur. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Set Complex Function

variable {n : ℕ} {ι : Type*} {d u v : ℂ}

namespace Paving
variable (T : Paving n ι) [Fintype ι]

omit [Fintype ι] in
include T in
theorem body (hn : 3 ≤ n) : Body (frame n 1) := by
  refine ⟨convex_convexHull .., ((crown_finite (by omega : 0 < n)).isCompact_convexHull _).isClosed, ?_⟩
  obtain ⟨i, _⟩ := mem_iUnion.mp (T.cover.symm ▸ sec_origin_mem hn : 0 ∈ ⋃ i, T.tile i)
  exact (T.cell i).body.thick.mono (interior_mono (T.sub i))

theorem sum_flux (hd : d ≠ 0) (W : ℂ → ℝ) :
    ∑ i, flux (T.tile i) d W = flux (frame n 1) d W := by
  have hr (i) := region_cell (T.cell i)
  have hs (i : ι) (_ : i ∈ Finset.univ) : HasFiniteSupport (fun z => tip (T.tile i) z d • W z) := by
    apply ((hr i).finite_tip hd).subset
    intro z hz
    exact fun he => hz (by simp only [show tip (T.tile i) z d = 0 from he, zero_smul])
  unfold flux
  rw [← finsum_sum_comm _ (fun z i => tip (T.tile i) z d • W z) hs]
  exact finsum_congr fun z => by rw [← Finset.sum_smul, sum_tip T.tile hr T.tiling.apart T.cover z hd]

end Paving

theorem height_scale_axis (d v : ℂ) (a : ℝ) :
    height (a • d) v = height d v / a := by
  change (v / (a • d)).im = (v / d).im / a
  rw [real_smul,mul_comm,div_mul_eq_div_div,div_ofReal_im]

theorem reverse_height_ne (hv : height u v ≠ 0) : height v u ≠ 0 := by
  intro h
  apply hv
  change (v/u).im = 0
  rw [← inv_div,inv_im,show (u/v).im = 0 from h,neg_zero,zero_div]

theorem parallel_smul (hd : d ≠ 0) (hu : u ≠ 0) (h : height d u = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ u = a • d := by
  obtain ⟨a,e⟩ := (height_eq hd).mp (show height d u = height d 0 by rw [h,map_zero])
  rw [zero_add] at e
  exact ⟨a,fun h => hu (e.trans (by rw [h,zero_smul])),e⟩

def weight (d z : ℂ) := along d z * height d z

private theorem flux_weight_neg (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0)
    (hd : d ≠ 0) (h : height d u = 0) :
    flux (para p u v) d (weight d) < 0 := by
  obtain ⟨a,ha,he⟩ := parallel_smul hd hu h
  have hl : along d u = a := by rw [he,map_smul,along_self hd,smul_eq_mul,mul_one]
  have hh : height d v = a * height u v := by
    rw [he,height_scale_axis,mul_div_cancel₀ _ ha]
  have hw : weight d (p+u) - weight d p - (weight d (p+u+v) - weight d (p+v)) =
      -(a^2 * height u v) := by
    simp only [weight,map_add,hl,h,hh]
    ring
  rw [flux_para hu hv hd,ite_eq_left (Or.inl h),ite_eq_left h,mul_one,hw]
  rcases lt_or_gt_of_ne hv with h' | h'
  · rw [ite_eq_right h'.not_gt,neg_one_mul,neg_neg]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) h'
  · rw [ite_eq_left h',one_mul]
    exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero ha) h')

theorem flux_weight_parallel (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0)
    (hd : d ≠ 0) (h : height d u = 0 ∨ height d v = 0) :
    flux (para p u v) d (weight d) < 0 := by
  rcases h with h | h
  · exact flux_weight_neg p hu hv hd h
  · rw [para_swap]
    exact flux_weight_neg p (by rintro rfl; exact hv (map_zero _)) (reverse_height_ne hv) hd h

namespace Paving
variable (T : Paving n ι) [Fintype ι]

/-- A quadratic boundary weight forces each direction of a parallelogram
to occur on the boundary, even for tilings with T-junctions. -/
theorem aligned (hn : 5 ≤ n) (t : ι) (ht : d = T.u t ∨ d = T.v t) :
    ∃ x ∈ crown n 1, height (dir n x) d = 0 := by
  have hd : d ≠ 0 := by
    rcases ht with rfl | rfl
    · exact T.hu t
    · intro h
      exact T.hv t (by rw [h,map_zero])
  have hflux : flux (frame n 1) d (weight d) < 0 := by
    rw [← T.sum_flux hd]
    apply Finset.sum_neg'
    · intro i _
      unfold tile
      by_cases h : height d (T.u i) = 0 ∨ height d (T.v i) = 0
      · exact (flux_weight_parallel _ (T.hu i) (T.hv i) hd h).le
      rw [flux_para (T.hu i) (T.hv i) hd,ite_eq_right h]
    · refine ⟨t, Finset.mem_univ t, flux_weight_parallel _ (T.hu t) (T.hv t) hd ?_⟩
      rcases ht with rfl | rfl
      · exact Or.inl (height_self _)
      · exact Or.inr (height_self _)
  have hf : ∃ z : ℂ, tip (frame n 1) z d ≠ 0 := by
    by_contra! h
    exact hflux.ne (finsum_eq_zero_of_forall_eq_zero (fun z => by simp [h]))
  obtain ⟨z,hz⟩ := hf
  rw [tip_body (T.body (by omega)) _ hd] at hz
  by_cases h : bottom (frame n 1) z d = 0
  · rw [h,zero_add] at hz
    have hd' := neg_ne_zero.mpr hd
    obtain ⟨x,hx,a,_,ha⟩ := (bottom_face hd' hz).align hn one_ne_zero hd'
    exact ⟨x,hx,by rw [ha,height_scale_axis,height_neg,height_self,neg_zero,zero_div]⟩
  obtain ⟨x,hx,a,_,ha⟩ := (bottom_face hd h).align hn one_ne_zero hd
  exact ⟨x,hx,by rw [ha,height_scale_axis,height_self,zero_div]⟩

end Paving

end Poly.HexStrip
