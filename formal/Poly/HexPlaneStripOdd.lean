module

public import Poly.HexStripFlux
public import Poly.TipFrame

@[expose] public section

/-!
# Odd regular polygons cannot be tiled by parallelograms

For the linear test function giving the coordinate along a fixed edge,
every parallelogram contributes zero. An odd regular polygon contributes
the increment along that single edge, since it has no opposite edge.
-/

noncomputable section
namespace Poly.HexStrip.Paving
open Set Hepta Complex

private theorem three_vertices {z : ℂ} (hz : z ∈ crown 3 1) :
    z = 1 ∨ z = root 3 ∨ z = root 3 ^ 2 := by
  obtain ⟨k,hk,e⟩ := (root_primitive (by decide : 0 < 3)).eq_pow_of_pow_eq_one
    ((show z^3 = 1^3 from hz).trans (one_pow _))
  rw [← e]
  interval_cases k <;> simp

/-- The frame side lemmas for larger polygons assume at least five sides.
For a triangle the third vertex alone is strictly above the base. -/
private theorem tip_triangle (hb : Body (frame 3 1)) (z : ℂ) :
    tip (frame 3 1) z (root 3 - 1) = bit (z = root 3) - bit (z = 1) := by
  let d := root 3 - 1
  have hd : d ≠ 0 := sub_ne_zero.mpr ((root_primitive (by decide : 0 < 3)).ne_one (by decide))
  have one : (1:ℂ) ∈ crown 3 1 := rfl
  have right : 1+d = root 3 := add_sub_cancel ..
  have same : height d (root 3) = height d 1 := by
    rw [← right,map_add,height_self,add_zero]
  have high : height d 1 < height d (root 3 ^ 2) := by
    rw [← sub_pos,← map_sub]
    change 0 < ((root 3 ^ 2 - 1) / d).im
    rw [show root 3 ^ 2 - 1 = (root 3 + 1)*d by unfold d; ring,
      mul_div_cancel_right₀ _ hd,add_im,one_im,add_zero]
    exact sec_root_im_pos le_rfl
  have low (x : ℂ) (hx : x ∈ crown 3 1) : height d 1 ≤ height d x := by
    rcases three_vertices hx with rfl | rfl | rfl
    · exact le_rfl
    · exact same.ge
    · exact high.le
  have hi : bottom (frame 3 1) z (-d) = 0 := by
    by_contra h
    have f := bottom_face (neg_ne_zero.mpr hd) h
    have hy := f.low _ (subset_convexHull ℝ _ (sec_vertex (by decide : 0 < 3) 2))
    have top (x : ℂ) (hx : x ∈ crown 3 1) (e : height (-d) x = height (-d) z) :
        x = root 3 ^ 2 := by
      have he := e.trans_le hy
      rw [height_neg,height_neg,neg_le_neg_iff] at he
      rcases three_vertices hx with rfl | rfl | rfl
      · exact (high.not_ge he).elim
      · exact (high.not_ge (he.trans_eq same)).elim
      · rfl
    obtain ⟨x,hx,y,hy,hne,ex,ey⟩ := f.vertices
    exact hne ((top x hx ex).trans (top y hy ey).symm)
  rw [tip_body hb z hd,hi,add_zero]
  suffices bottom (frame 3 1) z d = bit (z = 1+d) - bit (z = 1) by rwa [right] at this
  refine bottom_segment hd (subset_convexHull ℝ _ one) ?_ ?_ ?_ z
  · exact fun _ hx => convexHull_min (fun _ hx => low _ hx)
      (convex_halfSpace_ge (height d).isLinear _) hx
  · rw [right]
    exact subset_convexHull ℝ _ ((root_primitive (by decide : 0 < 3)).pow_eq_one.trans
      (one_pow _).symm)
  · intro x hx he
    rw [right,← convexHull_pair]
    apply convexHull_mono _ (cut_hull low hx he)
    rintro w ⟨hw,hw'⟩
    rcases three_vertices hw with rfl | rfl | rfl
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton _)
    · exact (high.ne hw'.symm).elim

private theorem tip_single_side {n : ℕ} (hn : 3 ≤ n) (ho : Odd n)
    (hb : Body (frame n 1)) (z : ℂ) :
    tip (frame n 1) z (root n - 1) = bit (z = root n) - bit (z = 1) := by
  by_cases h : n = 3
  · subst n
    exact tip_triangle hb z
  have h5 : 5 ≤ n := by obtain ⟨k,hk⟩ := ho; omega
  have he : -(dir n 1) = dir n (-1) := by rw [dir,dir,neg_mul]
  have hl : (-1:ℂ)^n ≠ 1^n := by rw [ho.neg_pow,one_pow]; norm_num
  rw [show root n - 1 = dir n 1 by rw [dir,one_mul],tip_body hb _ (dir_ne h5 one_ne_zero),
    he,frame_bottom h5 norm_one norm_one,frame_bottom h5 norm_one (by simp : ‖(-1:ℂ)‖ = 1),
    ite_eq_left rfl,ite_eq_right hl,one_mul,add_zero]

theorem not_odd {n : ℕ} {ι : Type*} [Fintype ι] (T : Paving n ι) (hn : 3 ≤ n) : ¬ Odd n := by
  intro ho
  let d := root n - 1
  have hd : d ≠ 0 := sub_ne_zero.mpr ((root_primitive (by omega : 0 < n)).ne_one (by omega))
  have zero (i : ι) : flux (T.tile i) d (along d) = 0 := by
    rw [tile,flux_para (T.hu i) (T.hv i) hd]
    split
    · simp only [map_add]
      ring
    · rfl
  have outer : flux (frame n 1) d (along d) = 1 := by
    simp only [flux,d,tip_single_side hn ho (T.body hn),tip_pair_weight]
    rw [← map_sub,along_self hd]
  exact one_ne_zero (α := ℝ)
    (outer.symm.trans ((T.sum_flux hd (along d)).symm.trans (Finset.sum_eq_zero (fun i _ => zero i))))

end Poly.HexStrip.Paving
