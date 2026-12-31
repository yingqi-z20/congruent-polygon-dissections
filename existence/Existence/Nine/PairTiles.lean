module

public import Existence.Nine.PairMotion
public import Existence.Nine.Generic
public import Poly.WindingBalance

/-! In the large fundamental triangle W2 the three initial placements
of W leave a fourth triangle. That triangle is exactly the rotated
image of the hole Wminus. We verify the subdivision by cancellation
of oriented edges away from the exceptional lines. -/

@[expose] public section
noncomputable section

namespace Existence.Nine.Pair
open Complex DihedralGroup Function Poly.Winding Rounding Set

private theorem image_tri (h : H) (u a b c : ℂ) :
    (fun x => gf h x + u) '' tri a b c =
      tri (gf h a + u) (gf h b + u) (gf h c + u) := by
  let e := (g h).toIsometryEquiv.trans (IsometryEquiv.addRight u)
  have he (x : ℂ) : e x = gf h x + u := by
    change g h x + u = _
    rw [g_apply]
  simp_rw [← he]
  rw [tri, Hepta.iso_hull e, image_insert_eq, image_insert_eq, image_singleton,tri]

theorem seed_zero : seed 0 '' Wt = tri 0 1 mid := by
  unfold Wt seed
  rw [image_tri]
  simp [initRot, show (0 : ZMod 3) ≠ 2 by decide, gf_one]

theorem seed_one : seed 1 '' Wt = tri 1 2 (1+mid) := by
  unfold Wt seed
  rw [image_tri]
  simp [initRot, show (1 : ZMod 3) ≠ 2 by decide, gf_one, add_comm mid, one_add_one_eq_two]

theorem seed_two : seed 2 '' Wt = tri 1 (1+mid) (1+U) := by
  have hm : U * (starRingEnd ℂ) mid = mid := by
    rw [mid,map_div₀,map_add,map_one,map_ofNat]
    linear_combination U_mul_conj / 2
  have h : ({1,U+1,mid+1} : Set ℂ) = {1,1+mid,1+U} := by
    rw [add_comm U, add_comm mid]
    ext; simp; tauto
  unfold Wt seed
  rw [image_tri]
  simp only [initRot,ite_true,show (2 : ZMod 3) ≠ 0 by decide,ite_false,mirror_apply,
    map_zero,map_one,mul_zero,zero_add,mul_one,hm,tri,h]

theorem hole : T '' Wminus = tri (1+U) mid 1 := by
  have hc : U^5 * (cr:ℂ) + (1+U) = mid := by
    rw [cr_eq,mid]
    linear_combination -(U+1) * U_pow_nine / 2
  have hd : U^5 * -(U^5) + (1+U) = 1 := by
    linear_combination -U * U_pow_nine
  have h : T = fun x => gf (r 5) x + (1+U) := funext fun x => by rw [T,rot_five]
  rw [h,Wminus,image_tri,rot_five,rot_five,rot_five,mul_zero,zero_add,hc,hd]

private theorem split_edge (y a b : ℂ) :
    edge y a ((a+b)/2) + edge y ((a+b)/2) b = edge y a b := by
  by_cases he : b = a
  · rw [he,show (a+a)/2 = a by ring]
    simp [edge]
  have hn := sub_ne_zero.mpr he
  have half : ((1/2:ℝ):ℂ) * (b-a) = (b-a)/2 := by push_cast; ring
  rw [edge_dir (s := 1/2) (by norm_num) hn (show (a+b)/2 - a = _ by rw [half]; ring),
    edge_dir (s := 1/2) (by norm_num) hn (show b - (a+b)/2 = _ by rw [half]; ring), edge]
  ring

private theorem winding {y a b c : ℂ} (hy : y ∈ D)
    (ha : a ∈ Kset) (hb : b ∈ Kset) (hc : c ∈ Kset) (hp : 0 < det (b-a) (c-a)) :
    ind (tri a b c) y = edge y a b + edge y b c + edge y c a :=
  (triangle hp (good_D hy ha hb hc hp)).symm

theorem split_large {y : ℂ} (hy : y ∈ D) :
    (∑ s : ZMod 3, ind (seed s '' Wt) y) + ind (T '' Wminus) y = ind W2 y := by
  have hu : 0 < U.im := Poly.sec_root_im_pos (by decide : 3 ≤ 9)
  have h0 : (0 : ℂ) ∈ Kset := Kset.zero_mem
  have h1 : (1 : ℂ) ∈ Kset := Kset.one_mem
  have h2 : (2 : ℂ) ∈ Kset := by simpa only [one_add_one_eq_two] using Kset.add_mem h1 h1
  have hp := Kset.add_mem h1 U_mem
  have hm := Kset.add_mem h1 mid_mem
  have hA : 0 < det ((1:ℂ)-0) (mid-0) := by simp [det,mid,hu]
  have hB : 0 < det ((2:ℂ)-1) ((1+mid)-1) := by norm_num [det,mid]; linarith
  have hC : 0 < det ((1+mid)-1) ((1+U)-1) := by norm_num [det,mid]; linarith
  have hF : 0 < det (mid-(1+U)) (1-(1+U)) := by norm_num [det,mid]; linarith
  have hL : 0 < det ((2:ℂ)-0) ((1+U)-0) := by norm_num [det]; linarith
  have hs : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [hs,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,
    seed_zero,seed_one,seed_two,hole,W2,
    winding hy h0 h1 mid_mem hA,winding hy h1 h2 hm hB,winding hy h1 hm hp hC,
    winding hy hp mid_mem h1 hF,winding hy h0 h2 hp hL]
  have ea := split_edge y 0 2
  have eb := split_edge y 2 (1+U)
  have ec := split_edge y (1+U) 0
  rw [show ((0:ℂ)+2)/2 = 1 by norm_num] at ea
  rw [show (2+(1+U))/2 = 1+mid by unfold mid; ring] at eb
  rw [show (1+U+0)/2 = mid by rw [add_zero,mid]] at ec
  rw [edge_rev y mid 1, edge_rev y (1+mid) 1, edge_rev y (1+U) 1]
  linear_combination ea + eb + ec

end Existence.Nine.Pair
