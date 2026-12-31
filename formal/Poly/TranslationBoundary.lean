/- Endpoint arguments adapted from Hepta/{Regular,Exterior}.lean,
   based on dtq1997/polygon-dissection, RegThree,
   cca097a75c1275f8a2d561c9a6cfe4070d8b05ca, Apache-2.0.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.Sector
public import Hepta.Exterior
public import Hepta.Additive

@[expose] public section

/-! Endpoint sums for all n ≥ 3. The base library states its support-line
lemmas for n ≥ 5. We include triangles and squares, and keep both
parallel sides in the even case. -/

noncomputable section
namespace Poly.Translation
open Set Hepta Complex AddMonoidAlgebra

variable {n : ℕ} {x y z a : ℂ}

private theorem above (hn : 3 ≤ n) (hz : z^n = 1) (h0 : z ≠ 1) (h1 : z ≠ root n) :
    0 < ((z-1)/(root n-1)).im := by
  by_cases h : 5 ≤ n
  · exact higher h hz h0 h1
  have hp : 0 < n := by omega
  let : NeZero n := ⟨hp.ne'⟩
  have hr := root_primitive hp
  have hd := sub_ne_zero.mpr (hr.ne_one (by omega))
  obtain ⟨j,hj,rfl⟩ := hr.eq_pow_of_pow_eq_one hz
  have hl : j = 2 ∨ (n = 4 ∧ j = 3) := by
    have : j ≠ 0 := by rintro rfl; exact h0 (pow_zero _)
    have : j ≠ 1 := by rintro rfl; exact h1 (pow_one _)
    omega
  rcases hl with rfl | ⟨rfl,rfl⟩
  · rw [show root n ^ 2 - 1 = (root n + 1)*(root n-1) by ring,
      mul_div_cancel_right₀ _ hd,add_im,one_im,add_zero]
    exact sec_root_im_pos hn
  · have h2 : root 4 ^ 2 = -1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (show (root 4 ^ 2)^2 = (1:ℂ)^2 by rw [← pow_mul,hr.pow_eq_one,one_pow]) with e|e
      · exact False.elim ((by decide : (2:ℕ) ≠ 0)
          (hr.pow_inj (by decide) (by decide) (e.trans (pow_zero _).symm)))
      exact e
    rw [show root 4 ^ 3 - 1 = (root 4 ^ 2 + root 4 + 1)*(root 4 - 1) by ring,
      mul_div_cancel_right₀ _ hd,h2,neg_add_cancel_comm]
    exact sec_root_im_pos hn

private theorem direction_ne (hn : 3 ≤ n) (hx : x ≠ 0) : dir n x ≠ 0 :=
  mul_ne_zero hx (sub_ne_zero.mpr ((root_primitive (by omega : 0 < n)).ne_one (by omega)))

private theorem strict (hn : 3 ≤ n) (hy : y ≠ 0) (hx : x ∈ crown n y) (hz : z ∈ crown n y)
    (h1 : z ≠ x) (h2 : z ≠ x*root n) :
    height (dir n x) x < height (dir n x) z := by
  have hx' := crown_ne hx (by omega) hy
  have hh := above hn (z := z/x) (by rw [div_pow,show z^n = x^n from Eq.trans hz (Eq.symm hx),
      div_self (pow_ne_zero _ hx')]) (mt (div_eq_one_iff_eq hx').mp h1)
      (mt (div_eq_iff_mul_eq hx').mp (by rw [mul_comm (root n) x]; exact h2.symm))
  rw [← sub_pos,← map_sub]
  change 0 < ((z-x)/(x*(root n-1))).im
  rwa [div_mul_eq_div_div,sub_div,div_self hx']

private theorem match_side (hn : 3 ≤ n) (hy : ‖y‖ = 1) (ha : ‖a‖ = 1)
    (h : Face (frame n y) z (dir n a)) : a ∈ crown n y := by
  have ha' := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have hy' := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  let d := dir n a
  have along {v w : ℂ} (hv : v ∈ crown n y) (hw : w ∈ crown n y)
      (hl : height d v = height d z) (hne : w ≠ v) {u : ℝ} (hu : 0 < u)
      (he : w = v + u • d) : a ∈ crown n y := by
    have e : w = v*root n := by
      by_contra ne
      have hh := strict hn hy' hv hw hne ne
      rw [← sub_pos,← map_sub,he,add_sub_cancel_left,map_smul,smul_eq_mul] at hh
      have h' : (dir n v/d).im < 0 := swap_div (pos_of_mul_pos_right hh hu.le)
      have h'' : height d v ≤ height d (v*root n) :=
        hl.trans_le (h.low _ (subset_convexHull ℝ _ (next_mem hv (by omega))))
      rw [← add_dir,map_add,le_add_iff_nonneg_right] at h''
      exact h'.not_ge h''
    rw [← add_dir] at e
    have hd : v*(root n-1) = u • (a*(root n-1)) := add_left_cancel (e.symm.trans he)
    rw [← smul_mul_assoc] at hd
    have hv' := mul_right_cancel₀
      (sub_ne_zero.mpr ((root_primitive (by omega : 0 < n)).ne_one (by omega))) hd
    have he' : ‖v/y‖ = 1 := norm_eq_one_of_pow_eq_one (n := n) (by
      rw [div_pow,show v^n = y^n from hv,div_self (pow_ne_zero _ hy')]) (by omega)
    rw [norm_div,hy,div_one,hv',norm_smul,Real.norm_eq_abs,abs_of_pos hu,ha,mul_one] at he'
    rwa [hv',he',one_smul] at hv
  obtain ⟨v,hv,w,hw,hne,he,hf⟩ := h.vertices
  obtain ⟨u,hu⟩ := (height_eq (direction_ne hn ha')).mp (hf.trans he.symm)
  rcases lt_trichotomy u 0 with hl|hl|hl
  · exact along hw hv hf hne (neg_pos.mpr hl) (by simp [hu,d])
  · exact (hne (by simpa [hl] using hu.symm)).elim
  · exact along hv hw he hne.symm hl hu

open Classical in
private theorem bottom_eq (hn : 3 ≤ n) (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) (z : ℂ) :
    bottom (frame n y) z (dir n a) =
      if a^n = y^n then bit (z = a*root n) - bit (z = a) else 0 := by
  have hy' := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hd := direction_ne hn (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero))
  split_ifs with h
  · change a ∈ crown n y at h
    have lo : Low (frame n y) a (dir n a) := by
      have low : crown n y ⊆ {w | height (dir n a) a ≤ height (dir n a) w} := by
        intro w hw
        change height (dir n a) a ≤ height (dir n a) w
        by_cases h1 : w = a
        · exact le_of_eq (congrArg _ h1.symm)
        by_cases h2 : w = a*root n
        · rw [h2,← add_dir,map_add,height_self,add_zero]
        exact (strict hn hy' h hw h1 h2).le
      exact fun _ hz => convexHull_min low (convex_halfSpace_ge (height _).isLinear _) hz
    rw [← add_dir]
    apply bottom_segment hd (subset_convexHull ℝ _ h) lo
      (by rw [add_dir]; exact subset_convexHull ℝ _ (next_mem h (by omega))) _ z
    intro w hw he
    rw [add_dir,← convexHull_pair]
    apply convexHull_mono _ (cut_hull (fun x hx => lo x (subset_convexHull ℝ _ hx)) hw he)
    rintro v ⟨hv,eq⟩
    by_contra hh
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at hh
    exact (strict hn hy' h hv hh.1 hh.2).ne eq.symm
  · by_contra h'
    exact h (match_side hn hy ha (bottom_face hd h'))

theorem ray_ne (hn : 3 ≤ n) (j : ℕ) : rayDir n j ≠ 0 :=
  direction_ne hn (pow_ne_zero _ (sec_root_ne _))

private theorem mass_bit (x z : ℂ) : (X x).coeff z = bit (z = x) := by
  by_cases h : z = x <;> simp [X,h,bit]

open Classical in
theorem outer (hn : 3 ≤ n) (u : Circle) (j : ℕ) (z : ℂ) :
    tip (frame n u) z (rayDir n j) =
      ((if (u:ℂ)^n = 1 then edge (root n) j else 0) +
        (if (u:ℂ)^n = (-1:ℂ)^n then opp (root n) j else 0)).coeff z := by
  let i : Fin n := ⟨0,by omega⟩
  have hb := frame_body (by omega : 0 < n)
    ((sector_cell hn i).thick.mono (interior_mono (sec_sub_frame hn i))) u
  have ha : ‖root n^j‖ = 1 := by rw [root_pow,cis_norm]
  have e : -dir n (root n^j) = dir n (-(root n^j)) := by rw [dir,dir,neg_mul]
  rw [tip_body hb _ (ray_ne hn j),rayDir,e,bottom_eq hn (Circle.norm_coe u) ha,
    bottom_eq hn (Circle.norm_coe u) (by rwa [norm_neg]),neg_mul,← pow_succ,
    neg_pow,root_pow_n (by omega : 0 < n),mul_one]
  simp only [eq_comm (a := (1:ℂ)), eq_comm (a := (-1:ℂ)^n)]
  split_ifs <;> simp [edge,opp,mass_bit]

end Poly.Translation
