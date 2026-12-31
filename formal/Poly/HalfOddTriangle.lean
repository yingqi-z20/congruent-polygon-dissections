module

public import Poly.HalfOddParity
public import Poly.HexPlaneTipBase
public import Poly.TipFrame

@[expose] public section

/-! Evaluating the weighted endpoint sum on an arbitrary oriented
triangle. Internal edges will cancel when triangles are joined. -/
noncomputable section
namespace Poly.HalfOdd
open Set Hepta Complex Function TriGrid
open scoped Classical

variable {a b c d : ℂ} {P : Set ℂ}

def ccw (a b c : ℂ) := (b-a).re*(c-a).im - (b-a).im*(c-a).re

theorem ccw_rot (a b c : ℂ) : ccw b c a = ccw a b c := by
  simp only [ccw,sub_re,sub_im]
  ring

theorem ccw_ne (h : 0 < ccw a b c) : b-a ≠ 0 := by
  intro he
  simp [ccw,he] at h

theorem ccw_height (h : 0 < ccw a b c) : height (b-a) a < height (b-a) c := by
  rw [← sub_pos,← map_sub]
  change 0 < ((c-a)/(b-a)).im
  rw [div_im,← sub_div]
  apply div_pos _ (normSq_pos.mpr (ccw_ne h))
  unfold ccw at h
  linarith

private theorem not_collinear (hd : d ≠ 0) (h : 0 < ccw a b c)
    (he : height d b = height d a) : height d c ≠ height d a := by
  intro hf
  obtain ⟨u,hu⟩ := (height_eq hd).mp he
  obtain ⟨v,hv⟩ := (height_eq hd).mp hf
  have h₁ : b-a = u • d := by rw [hu,add_sub_cancel_left]
  have h₂ : c-a = v • d := by rw [hv,add_sub_cancel_left]
  simp only [ccw,h₁,h₂,smul_re,smul_im,smul_eq_mul] at h
  linarith

theorem tri_cycle (a b c : ℂ) : tri b c a = tri a b c := by
  rw [tri,tri,pair_comm c,insert_comm b]

private theorem tip_side (hc : Body (tri a b c)) (h : 0 < ccw a b c)
    (hd : d ≠ 0) (he : height d b = height d a) (z : ℂ) :
    tip (tri a b c) z d = bit (z=b) - bit (z=a) := by
  let v := b-a
  have hv : v ≠ 0 := ccw_ne h
  have h₁ : height v a < height v c := ccw_height h
  have h₂ : height v b = height v a := by rw [← sub_eq_zero,← map_sub]; exact height_self v
  have ha : a ∈ tri a b c := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ tri a b c := subset_convexHull ℝ _ (by simp)
  have hc' : c ∈ tri a b c := subset_convexHull ℝ _ (by simp)
  have hl : Low (tri a b c) a v := by
    have hs : ({a,b,c} : Set ℂ) ⊆ {w | height v a ≤ height v w} := by
      simp [insert_subset_iff,h₂,h₁.le]
    exact fun _ hz => convexHull_min hs (convex_halfSpace_ge (height v).isLinear _) hz
  have hs (w : ℂ) (hw : w ∈ tri a b c) (e : height v w = height v a) :
      w ∈ segment ℝ a b := by
    rw [← convexHull_pair]
    apply convexHull_mono _ (cut_hull (fun x hx => hl x (subset_convexHull ℝ _ hx)) hw e)
    rintro x ⟨h',h''⟩
    simp only [mem_insert_iff,mem_singleton_iff] at h' ⊢
    grind
  have hneg : bottom (tri a b c) z (-v) = 0 := by
    by_contra hne
    have hf := bottom_face (neg_ne_zero.mpr hv) hne
    have hmax := hf.low c hc'
    obtain ⟨u,hu,w,hw,huw,hu',hw'⟩ := hf.vertices
    simp only [height_neg,mem_insert_iff,mem_singleton_iff] at hu hw hu' hw' hmax
    grind
  have hu : height d v = 0 := by rw [show v = b-a from rfl,map_sub,he,sub_self]
  rw [HexStrip.tip_parallel hc hd hv hu, tip_body hc _ hv,hneg,add_zero]
  have he' : a+v = b := add_sub_cancel ..
  have hh := bottom_segment hv ha hl (he'.symm ▸ hb) (by rw [he']; exact hs) z
  rwa [he'] at hh

private theorem tip_none (hc : Body (tri a b c)) (hd : d ≠ 0)
    (h₁ : height d b ≠ height d a) (h₂ : height d c ≠ height d b)
    (h₃ : height d a ≠ height d c) (z : ℂ) : tip (tri a b c) z d = 0 := by
  have h₀ {v : ℂ} (hv : v ≠ 0) (hx : height v b ≠ height v a)
      (hy : height v c ≠ height v b) (hz : height v a ≠ height v c) :
      bottom (tri a b c) z v = 0 := by
    by_contra hne
    obtain ⟨u,hu,w,hw,huw,hu',hw'⟩ := (bottom_face hv hne).vertices
    simp only [mem_insert_iff,mem_singleton_iff] at hu hw
    grind
  rw [tip_body hc _ hd,h₀ hd h₁ h₂ h₃,h₀ (neg_ne_zero.mpr hd)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃),add_zero]

def directed (W : Weight) (a b : ℂ) (d : Circle) : ℤ :=
  if height d b = height d a then W b d - W a d else 0

def sideScore (W : Weight) (a b : ℂ) : ℤ := ∑ᶠ d, directed W a b d

theorem atDir_triangle (W : Weight) (hc : Body (tri a b c)) (h : 0 < ccw a b c)
    (d : Circle) : atDir W (tri a b c) d =
      directed W a b d + directed W b c d + directed W c a d := by
  have hd := Circle.coe_ne_zero d
  have h' : 0 < ccw b c a := by rwa [ccw_rot]
  have h'' : 0 < ccw c a b := by rwa [ccw_rot,ccw_rot]
  have hs {u v w : ℂ} (he : tri u v w = tri a b c) (hp : 0 < ccw u v w)
      (hx : height d v = height d u) : atDir W (tri a b c) d = W v d - W u d := by
    rw [← he]
    rw [← he] at hc
    simp_rw [atDir,tip_side hc hp hd hx]
    exact tip_pair_weight (fun z => W z d) _ _
  unfold directed
  by_cases h₁ : height d b = height d a
  · have h₃ := not_collinear hd h h₁
    rw [hs rfl h h₁,ite_eq_left h₁,ite_eq_right (h₃.trans_eq h₁.symm),
      ite_eq_right h₃.symm,add_zero,add_zero]
  rw [ite_eq_right h₁,zero_add]
  by_cases h₂ : height d c = height d b
  · have h₃ := not_collinear hd h' h₂
    rw [hs (tri_cycle ..) h' h₂,ite_eq_left h₂,ite_eq_right (h₃.trans_eq h₂.symm),add_zero]
  rw [ite_eq_right h₂,zero_add]
  by_cases h₃ : height d a = height d c
  · rw [hs ((tri_cycle b c a).trans (tri_cycle a b c)) h'' h₃,ite_eq_left h₃]
  · simp only [atDir,tip_none hc hd h₁ h₂ h₃,zero_smul,finsum_zero,ite_eq_right h₃]

private def asDir (d : ℂ) (hd : ‖d‖ = 1) : Circle :=
  ⟨d,by change d ∈ Metric.sphere (0:ℂ) 1; rwa [Metric.mem_sphere,dist_zero_right]⟩

private theorem dir_support (W : Weight) (hd : ‖d‖ = 1) {t : ℝ} (ht : t ≠ 0)
    (hb : b = a + t • d) :
    support (directed W a b) ⊆
      ({asDir d hd,
        -(asDir d hd)}
        : Finset Circle) := by
  intro e he
  have hx : height e b = height e a := by
    by_contra h
    exact he (ite_eq_right h)
  rw [hb,map_add,map_smul,smul_eq_mul,add_eq_left] at hx
  have hy := (mul_eq_zero.mp hx).resolve_left ht
  obtain ⟨r,hr⟩ := (height_eq (Circle.coe_ne_zero e)).mp
    (show height e d = height e 0 by rw [hy,map_zero])
  rw [zero_add] at hr
  have hx : |r| = 1 := by simpa [hr,norm_smul] using hd
  rw [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with rfl|rfl
  · exact Or.inl (Circle.ext (by change (e:ℂ) = d; simpa using hr.symm))
  · exact Or.inr (Circle.ext (by change (e:ℂ) = -d; simpa using congrArg Neg.neg hr.symm))

theorem unit_dir {a b : ℂ} (h : b-a ≠ 0) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ b = a + ‖b-a‖ • d := by
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨‖b-a‖⁻¹ • (b-a),?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
  · rw [smul_smul,mul_inv_cancel₀ hn,one_smul,add_sub_cancel]

theorem sideScore_value (W : Weight) (hd : ‖d‖ = 1) {t : ℝ} (ht : t ≠ 0)
    (hb : b = a + t • d) :
    sideScore W a b = W b d - W a d + (W b (-d) - W a (-d)) := by
  let e : Circle := asDir d hd
  have he : e ≠ -e := by
    intro hh
    have h : (e:ℂ) = -(e:ℂ) := by simpa using congrArg (fun u : Circle => (u:ℂ)) hh
    have hz : 2 * (e:ℂ) = 0 := by linear_combination h
    exact Circle.coe_ne_zero e ((mul_eq_zero.mp hz).resolve_left two_ne_zero)
  have hx : height e b = height e a := by rw [hb]; exact height_line ..
  have hy : height (-e : Circle) b = height (-e : Circle) a := by simp [hx]
  rw [sideScore, finsum_eq_sum_of_support_subset _ (dir_support W hd ht hb)]
  change (∑ u ∈ ({e,-e} : Finset Circle), directed W a b u) = _
  rw [Finset.sum_pair he,directed,directed,ite_eq_left hx,ite_eq_left hy]
  rfl

private theorem side_finite (W : Weight) (h : b-a ≠ 0) :
    HasFiniteSupport (directed W a b) := by
  obtain ⟨d,hd,hb⟩ := unit_dir h
  exact (Finset.finite_toSet _).subset (dir_support W hd (norm_ne_zero_iff.mpr h) hb)

theorem sideScore_reverse (W : Weight) (a b : ℂ) :
    sideScore W b a = -sideScore W a b := by
  rw [sideScore,sideScore,← finsum_neg_distrib]
  exact finsum_congr fun d => by
    by_cases h : height d a = height d b <;> simp [directed,h,eq_comm]

theorem score_triangle (W : Weight) (hc : Body (tri a b c)) (h : 0 < ccw a b c) :
    score W (tri a b c) = sideScore W a b + sideScore W b c + sideScore W c a := by
  have h₁ := side_finite W (ccw_ne h)
  have h₂ := side_finite W (ccw_ne (a := b) (b := c) (c := a) (by rwa [ccw_rot]))
  have h₃ := side_finite W (ccw_ne (a := c) (b := a) (c := b) (by rwa [ccw_rot,ccw_rot]))
  simp_rw [score,atDir_triangle W hc h]
  have h₄ : HasFiniteSupport (fun d => directed W a b d + directed W b c d) := h₁.add h₂
  rw [finsum_add_distrib h₄ h₃, finsum_add_distrib h₁ h₂]
  rfl

end Poly.HalfOdd
