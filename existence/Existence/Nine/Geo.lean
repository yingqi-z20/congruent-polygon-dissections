module

public import Existence.Nine.GeoBasic

/-! Fundamental regions of the nonagon and the complementary layer. -/
@[expose] public section
noncomputable section

namespace Existence.Nine
open Poly.Winding Complex DihedralGroup Set
open scoped ComplexConjugate Classical

namespace Geo

theorem pos_Wminus : 0 < det ((cr:ℂ) - 0) (e - 0) := by
  simpa [det] using mul_pos cr_pos e_im

theorem pos_Yfirst : 0 < det (2 - (cr:ℂ)) (1+U - cr) := by
  norm_num [det]
  exact mul_pos (by linarith [cr_lt]) (Poly.sec_root_im_pos (n := 9) (by decide))

theorem pos_Ysecond : 0 < det (1+U - (cr:ℂ)) (e - cr) := by
  rw [outer]
  have hh : 0 < (2*cr*cr-cr) := by nlinarith [cr_half,cr_pos]
  norm_num [det, e_re]
  exact mul_pos hh e_im

theorem mem_Wminus {x : ℂ} : x ∈ Wminus ↔ wedge x ∧ x.re ≤ cr := by
  have h₁ : det ((cr:ℂ) - 0) (x - 0) = cr * x.im := by simp [det]
  have h₂ : det (e - cr) (x - cr) = e.im * (cr - x.re) := by
    simp only [det, sub_re, sub_im, ofReal_re, ofReal_im, e_re]
    ring
  have h₃ : det (0 - e) (x - e) = det x e := by
    simp only [det, sub_re, sub_im, zero_re, zero_im]
    ring
  change x ∈ tri 0 cr e ↔ _
  rw [mem_tri pos_Wminus, h₁, h₂, h₃, mul_nonneg_iff_of_pos_left cr_pos,
    mul_nonneg_iff_of_pos_left e_im, sub_nonneg, wedge]
  tauto


theorem mem_half_P (x : ℂ) :
    x/2 ∈ P ↔ ∀ k : ℕ, k < 9 → -(2*cr) ≤ (U^k * x).re := by
  rw [mem_P]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [← mul_div_assoc, div_ofNat_re, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  ring_nf

theorem gf_half (h : H) (x : ℂ) : gf h (x/2) = gf h x / 2 := by
  cases h <;> simp [gf, map_ofNat, mul_div_assoc]

theorem Wt_cover (x : ℂ) : x ∈ P ↔ ∃ h : H, gf h⁻¹ x ∈ Wt := by
  constructor
  · intro hx
    obtain ⟨j,hj,_⟩ := choose_wedge x
    refine ⟨j⁻¹, ?_⟩
    rw [inv_inv, mem_Wt, proj_rot]
    exact ⟨hj, neg_le.mp ((mem_P _).mp ((gf_P j _).mpr hx) 4 (by decide))⟩
  · rintro ⟨h, hh⟩
    exact (gf_P _ _).mp (Wt_sub hh)

theorem c_W2 : (cr:ℂ) ∈ W2 := by
  rw [mem_W2, wedge, proj_eq]
  simp only [ofReal_re, ofReal_im, det, e_re, zero_mul, sub_zero, mul_zero, add_zero]
  exact ⟨⟨le_rfl, mul_nonneg cr_pos.le e_im.le⟩, by nlinarith [cr_lt,cr_pos]⟩

theorem e_W2 : e ∈ W2 := by
  rw [mem_W2, wedge, proj_eq, det, e_re]
  exact ⟨⟨e_im.le, by linarith⟩, by nlinarith [circle, cr_half]⟩

theorem Wminus_sub : Wminus ⊆ W2 := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  exact insert_subset (subset_convexHull ℝ _ (mem_insert _ _))
    (insert_subset c_W2 (singleton_subset_iff.mpr e_W2))

theorem Y0_sub : Y0 ⊆ W2 ∩ {x | cr ≤ x.re} := by
  have hc : Convex ℝ (W2 ∩ {x | cr ≤ x.re}) :=
    (convex_convexHull ℝ _).inter (convex_halfSpace_ge reLm.isLinear cr)
  have h1 : (cr:ℂ) ∈ W2 ∩ {x | cr ≤ x.re} := ⟨c_W2, by simp⟩
  have h2 : (2:ℂ) ∈ W2 ∩ {x | cr ≤ x.re} := by
    refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
    norm_num
    linarith [cr_lt]
  have h3 : 1+U ∈ W2 ∩ {x | cr ≤ x.re} := by
    refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
    rw [mem_ofPred_eq, outer]
    norm_num [e_re]
    nlinarith [cr_half, cr_pos]
  have h4 : e ∈ W2 ∩ {x | cr ≤ x.re} := ⟨e_W2, e_re.ge⟩
  exact union_subset (convexHull_min
    (insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3))) hc)
    (convexHull_min (insert_subset h1 (insert_subset h3 (singleton_subset_iff.mpr h4))) hc)


theorem diag_reverse (x : ℂ) :
    det ((cr:ℂ) - (1+U)) (x - (1+U)) = -det (1+U-cr) (x-cr) := by
  simp only [det, sub_re, sub_im]
  ring

theorem mem_Y0 {x : ℂ} : x ∈ Y0 ↔ x ∈ W2 ∧ cr ≤ x.re := by
  refine ⟨fun h => Y0_sub h, ?_⟩
  rintro ⟨h,hc⟩
  obtain ⟨⟨hx,hd⟩,hp⟩ := mem_W2.mp h
  rcases le_total (det (1+U-cr) (x-cr)) 0 with hdiag|hdiag
  · left
    refine (mem_tri pos_Yfirst).mpr ⟨?_, ((mem_tri pos_W2).mp h).2.1, ?_⟩
    · norm_num [det]
      exact mul_nonneg (by linarith [cr_lt]) hx
    · rw [diag_reverse, neg_nonneg]
      exact hdiag
  · right
    refine (mem_tri pos_Ysecond).mpr ⟨hdiag, ?_, ?_⟩
    · have he : det (e - (1+U)) (x - (1+U)) = (2 * cr - 1) * det x e := by
        rw [outer]
        norm_num [det]
        ring
      rw [he]
      exact mul_nonneg (by linarith [cr_half]) hd
    · norm_num [det, e_re]
      exact mul_nonneg e_im.le (sub_nonneg.mpr hc)


theorem Y0_cover (x : ℂ) : x ∈ Y ↔ ∃ h : H, gf h⁻¹ x ∈ Y0 := by
  constructor
  · intro hx
    obtain ⟨h, hw, hm⟩ := choose_wedge x
    have hh := (gf_Y h x).mpr hx
    obtain ⟨j,hj⟩ := ((mem_Y _).mp hx).2
    refine ⟨h⁻¹, ?_⟩
    rw [inv_inv, mem_Y0, mem_W2, proj_rot]
    exact ⟨⟨hw,neg_le.mp (hh.1 4 (by decide))⟩, hj.trans (hm j)⟩
  · rintro ⟨j, hj⟩
    obtain ⟨h₂,hc⟩ := mem_Y0.mp hj
    exact (gf_Y j⁻¹ x).mp ⟨(mem_half_P _).mp (Wt_sub (W2_mem.mp h₂)),
      0, by decide, by simpa using hc⟩

theorem eq_triangle : Wt = Poly.Fundamental.triangle (n := 9) (by decide) := by
  rw [Poly.Fundamental.triangle, Poly.Fan.half_slice,
    Poly.Fan.slice_hull (by norm_num : (0:ℝ) < 1/2)]
  let m := (Poly.Fundamental.base (n := 9) (by decide)).toLinearMap
  change Wt = m '' _
  rw [LinearMap.image_convexHull]
  have h (p : ℝ × ℝ) : m p = (p.1:ℂ) + p.2 * U := Poly.Fundamental.base_apply _ _
  simp only [image_insert_eq, image_singleton, h, ofReal_one, ofReal_zero, zero_mul, add_zero]
  have he : (((1/2:ℝ):ℂ) + ((1/2:ℝ):ℂ) * U) = mid := by
    push_cast
    rw [mid]
    ring
  rw [he, Wt, tri, Set.insert_comm (1:ℂ)]

theorem Wt_tiling : Poly.Tiling P (fun h : H => gf h '' Wt) := by
  apply (Poly.Fundamental.full_tiling (n := 9) (by decide)).relabel
  · intro i
    rw [← Hepta.iso_int]
    exact (Poly.Fundamental.triangle_cell _).thick.image _
  · rintro ⟨b,i⟩
    have hv : (i.val : ZMod 9).val = i.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    cases b
    · refine ⟨r (i.val : ZMod 9), ?_⟩
      rw [eq_triangle]
      exact image_congr fun z _ => by rw [gf, Poly.Common.sym_apply, hv]; rfl
    · refine ⟨sr (-(i.val : ZMod 9)), ?_⟩
      rw [eq_triangle]
      exact image_congr fun z _ => by rw [gf, Poly.Common.sym_apply, neg_neg, hv]; rfl
  · simp [H, DihedralGroup.card]

theorem Wt_int {x : ℂ} (h : x ∈ D) (hw : x ∈ Wt) : x ∈ interior Wt := by
  let O := {z : ℂ | 0 < det (1-0) (z-0)} ∩
    ({z : ℂ | 0 < det (mid-1) (z-1)} ∩ {z : ℂ | 0 < det (0-mid) (z-mid)})
  have ho : IsOpen O := (isOpen_lt continuous_const (continuous_det _ _)).inter
    ((isOpen_lt continuous_const (continuous_det _ _)).inter
      (isOpen_lt continuous_const (continuous_det _ _)))
  have hs : O ⊆ Wt := fun _ hz =>
    (mem_tri pos_Wt).mpr ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩
  obtain ⟨_,_,_,ha,hb,hc⟩ := good_D h Kset.zero_mem Kset.one_mem mid_mem pos_Wt
  obtain ⟨h1,h2,h3⟩ := (mem_tri pos_Wt).mp hw
  exact interior_maximal hs ho ⟨h1.lt_of_ne ha.symm,h2.lt_of_ne hb.symm,h3.lt_of_ne hc.symm⟩


theorem Wt_unique {x : ℂ} (hx : x ∈ D) {i j : H}
    (hi : gf i⁻¹ x ∈ Wt) (hj : gf j⁻¹ x ∈ Wt) : i = j := by
  have aux (h : H) (hh : gf h⁻¹ x ∈ Wt) : x ∈ interior (gf h '' Wt) := by
    have he : gf h = (g h).toIsometryEquiv := funext fun z => (g_apply _ z).symm
    rw [he, ← Hepta.iso_int]
    exact ⟨_, Wt_int ((gf_D _ _).mpr hx) hh, (g_apply _ _).trans (gf_inv' h x)⟩
  by_contra hn
  exact Set.disjoint_left.mp (Wt_tiling.apart hn) (aux i hi) (aux j hj)

theorem half_D {x : ℂ} (hx : x ∈ D) : x / 2 ∈ D := by
  intro p hp d hd hne he
  apply hx _ (Kset.mul_mem (ofNat_mem Kset 2) hp) _ hd hne
  rw [show x - 2*p = 2*(x/2 - p) by ring]
  norm_num [det] at he ⊢
  linarith

theorem ind_orbit {x : ℂ} {A B : Set ℂ} (hc : x ∈ A ↔ ∃ h : H, gf h⁻¹ x ∈ B)
    (hu : ∀ i j : H, gf i⁻¹ x ∈ B → gf j⁻¹ x ∈ B → i = j) :
    ∑ h : H, ind B (gf h⁻¹ x) = ind A x := by
  by_cases h : x ∈ A
  · obtain ⟨j,hj⟩ := hc.mp h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [ind, h, hj]
    · intro i _ hij
      exact ite_eq_right fun hi => hij (hu i j hi hj)
  · have hn : ∀ j : H, gf j⁻¹ x ∉ B := fun j hj => h (hc.mpr ⟨j,hj⟩)
    simp [ind, h, hn]

end Geo
open Geo

theorem exists_Wt {x : ℂ} (hx : x ∈ P) : ∃ h : H, gf h⁻¹ x ∈ Wt := (Wt_cover x).mp hx

theorem sum_Wt {x : ℂ} (hx : x ∈ D) : ∑ h : H, ind Wt (gf h⁻¹ x) = ind P x :=
  ind_orbit (Wt_cover x) (fun _ _ => Wt_unique hx)

theorem sum_Y0 {x : ℂ} (hx : x ∈ D) : ∑ h : H, ind Y0 (gf h⁻¹ x) = ind Y x := by
  apply ind_orbit (Y0_cover x)
  intro i j hi hj
  apply Wt_unique (half_D hx)
  · rw [gf_half]
    exact W2_mem.mp (Y0_sub hi).1
  · rw [gf_half]
    exact W2_mem.mp (Y0_sub hj).1


theorem split_Y0 {x : ℂ} (hx : x ∈ D) :
    ind (tri (cr:ℂ) 2 (1+U)) x + ind (tri (cr:ℂ) (1+U) (-(U^5))) x = ind Y0 x := by
  have hd : x ∈ tri (cr:ℂ) 2 (1+U) → x ∉ tri (cr:ℂ) (1+U) e := by
    intro h1 h2
    have ha := ((mem_tri pos_Yfirst).mp h1).2.2
    rw [diag_reverse] at ha
    have hb := ((mem_tri pos_Ysecond).mp h2).1
    have hg := good_D hx cr_mem (Kset.add_mem Kset.one_mem U_mem)
      (Kset.neg_mem (Kset.pow_mem U_mem _)) pos_Ysecond
    exact hg.2.2.2.1 (by linarith)
  by_cases h : x ∈ tri (cr:ℂ) 2 (1+U)
  · have hn := hd h
    simp only [e] at hn
    simp [ind, Y0, h, hn]
  · simp [ind, Y0, h]

theorem split_W2 {x : ℂ} (hx : x ∈ D) : ind Wminus x + ind Y0 x = ind W2 x := by
  have hne : x.re ≠ cr := by simpa only [ofReal_re] using re_ne_D hx cr_mem
  by_cases h : x ∈ W2
  · have hw := (mem_W2.mp h).1
    rcases lt_or_gt_of_ne hne with hl|hr
    · simp [ind, mem_Wminus, mem_Y0, h, hw, hl.le, hl.not_ge]
    · simp [ind, mem_Wminus, mem_Y0, h, hw, hr.le, hr.not_ge]
  · have hn : x ∉ Wminus := fun h' => h (Wminus_sub h')
    simp [ind, mem_Y0, h, hn]

end Existence.Nine
