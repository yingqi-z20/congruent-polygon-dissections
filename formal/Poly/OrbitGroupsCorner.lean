module

public import Poly.OrbitMotion
public import Poly.CommonFar
public import Poly.Center

@[expose] public section

/-! A corner occupied by a congruent copy of a dihedrally invariant
region forces a reflection symmetry of that very copy. This treats the
singleton left by full orbits without a general rotation theorem. -/

noncomputable section
namespace Poly.OrbitGroups
open Set Hepta Complex Common
open scoped ComplexConjugate

variable {n : ℕ} {P : Set ℂ}

/-- Invariance under every symmetry of the frame. -/
def Stable (n : ℕ) (P : Set ℂ) : Prop :=
  ∀ g : Iso, g '' frame n 1 = frame n 1 → g '' P = P

theorem Stable.mul (h : Stable n P) {u z : ℂ} (hu : u ∈ crown n 1)
    (hn : 0 < n) (hz : z ∈ P) : u*z ∈ P := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i,hi,he⟩ := (root_primitive hn).eq_pow_of_pow_eq_one
    (show u^n = 1 from Eq.trans hu (one_pow n))
  let t : Bool × Fin n := (false,⟨i,hi⟩)
  have mem := mem_image_of_mem (sym n t) hz
  rw [h _ (sym_frame hn t),sym_apply] at mem
  simpa [t,he] using mem

theorem Stable.mirror (h : Stable n P) (hn : 0 < n) :
    conj '' P = P := by
  let t : Bool × Fin n := (true,⟨0,hn⟩)
  have he : ⇑(sym n t) = conj := by funext z; simp [sym_apply,t]
  simpa only [he] using h _ (sym_frame hn t)

/-- The intersection of the supporting half-planes is the polygon of
radius R. The norm bound includes the degenerate case R = 0. -/
theorem support_polygon (hn : 3 ≤ n) (w : ℂ) (R : ℝ)
    (hb : ∀ q ∈ crown n 1, secScore n q w ≤ R * (1+(root n).re)) :
    ‖w‖ ≤ R ∧ (0 < R → w / (R:ℂ) ∈ frame n 1) := by
  have hn' : 0 < n := by omega
  let _ : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨q,hq,hm⟩ := exists_max_image (crown n 1) (fun q => secScore n q w)
    (crown_finite hn') ⟨1,rfl⟩
  obtain ⟨j,hj,rfl⟩ := (root_primitive hn').eq_pow_of_pow_eq_one
    (show q^n = 1 from Eq.trans hq (one_pow n))
  let i : Fin n := ⟨j,hj⟩
  have hq' := pow_ne_zero j (sec_root_ne n)
  have hr := sec_root_im_pos hn
  have h₁ := sub_nonpos.mpr (hm _ (next_mem hq hn'))
  have hd := secScore_diff n (root n ^ j * root n) w
  rw [mul_div_cancel_right₀ _ (sec_root_ne n)] at hd
  rw [hd] at h₁
  have hr' : root n ∈ crown n 1 := (root_primitive hn').pow_eq_one.trans (one_pow _).symm
  have h₂ := sub_nonneg.mpr (hm _ (crown_div one_ne_zero hq hr'))
  rw [secScore_diff] at h₂
  have h₃ := hb _ hq
  obtain ⟨⟨a,b⟩,rfl⟩ := (secEquiv hn i).surjective w
  have ha : 0 ≤ a := by
    rw [secEquiv_apply, mul_div_mul_left _ _ hq', add_div,
      mul_div_cancel_right₀ _ (sec_root_ne n), div_eq_mul_inv,
      inv_eq_conj (show ‖root n‖ = 1 from cis_norm _), add_im, ofReal_im, add_zero,
      mul_im, ofReal_re, conj_im, ofReal_im, zero_mul, add_zero] at h₁
    exact nonneg_of_mul_nonpos_left
      (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left h₁ hr) zero_lt_two) (neg_lt_zero.mpr hr)
  have hb' : 0 ≤ b := by
    rw [secEquiv_apply, mul_div_cancel_left₀ _ hq', add_im, ofReal_im, zero_add,
      mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at h₂
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h₂ hr) zero_lt_two) hr
  rw [secScore_eval hn i (a,b)] at h₃
  have hab : a+b ≤ R := (mul_le_mul_iff_left₀ (by linarith [(sec_root_re_bounds hn).1] :
      0 < 1 + (root n).re)).mp h₃
  have hw : ‖secEquiv hn i (a,b)‖ ≤ a+b := by
    rw [secEquiv_apply_smul]
    refine (norm_add_le _ _).trans ?_
    simp [Real.norm_of_nonneg ha,Real.norm_of_nonneg hb',root]
  refine ⟨hw.trans hab, fun hpos => ?_⟩
  have hm' : secEquiv hn i (a,b) / (R:ℂ) = secEquiv hn i (a/R,b/R) := by
    simp only [secEquiv_apply,ofReal_div]
    ring
  rw [hm']
  apply sec_sub_frame hn
  rw [secEquiv_mem_sec]
  exact ⟨div_nonneg ha hpos.le, div_nonneg hb' hpos.le,
    by rw [← add_div]; exact (div_le_one hpos).mpr hab⟩

/-- A point satisfying every supporting inequality at radius R has
norm at most R. Equality is possible only at a vertex. -/
theorem support_radius (hn : 3 ≤ n) (w : ℂ) (R : ℝ)
    (hb : ∀ q ∈ crown n 1, secScore n q w ≤ R * (1+(root n).re)) :
    ‖w‖ ≤ R ∧ (R ≤ ‖w‖ → ∃ q ∈ crown n 1, w = R*q) := by
  obtain ⟨hw,hc⟩ := support_polygon hn w R hb
  refine ⟨hw, fun h => ?_⟩
  have he := le_antisymm hw h
  by_cases hR : R = 0
  · exact ⟨1,rfl,by rw [hR] at he ⊢; simp [norm_eq_zero.mp he]⟩
  have hpos : 0 < R := lt_of_le_of_ne ((norm_nonneg _).trans hw) (Ne.symm hR)
  have hu : ‖w / (R:ℂ)‖ = 1 := by
    rw [norm_div,he,Complex.norm_real,Real.norm_of_nonneg hpos.le,div_self hR]
  exact ⟨_,unit_crown (by omega) (hc hpos) hu,(mul_div_cancel₀ _ (ofReal_ne_zero.mpr hR)).symm⟩

theorem rotate_score (n : ℕ) {t q : ℂ} (ht : t ≠ 0) (hq : q ≠ 0) (z : ℂ) :
    secScore n t (t / q * z) = secScore n q z := by
  rw [secScore_apply,secScore_apply]
  have hr := sec_root_ne n
  congr 2 <;> field_simp

private theorem corner_image (hn : 3 ≤ n) (h : Stable n P) (c u : ℂ)
    (hs : (fun y => c + u*y) '' P ⊆ frame n 1)
    (hv : (1:ℂ) ∈ (fun y => c + u*y) '' P) :
    ∀ z ∈ (fun y => c + u*y) '' P, conj z ∈ (fun y => c + u*y) '' P := by
  have hn' : 0 < n := by omega
  have h1 : (1:ℂ) ∈ crown n 1 := rfl
  have hr : root n ∈ crown n 1 := (root_primitive hn').pow_eq_one.trans (one_pow _).symm
  have hr' := crown_div one_ne_zero h1 hr
  obtain ⟨x,hx,hv⟩ := hv
  let p := u*x
  change c+p = 1 at hv
  have bound (t : ℂ) (ht : t ∈ crown n 1) (ht' : secScore n t 1 = 1+(root n).re)
      (y : ℂ) (hy : y ∈ P) (q : ℂ) (hq : q ∈ crown n 1) :
      secScore n q (u*y) ≤ secScore n t p := by
    have hm : c+(t/q)*(u*y) ∈ frame n 1 :=
      hs ⟨(t/q)*y,h.mul (crown_div one_ne_zero ht hq) hn' hy,by dsimp; ring⟩
    have hb := secScore_bound hn ht hm
    rw [← ht',← hv,map_add,map_add,add_le_add_iff_left] at hb
    rwa [rotate_score n (crown_ne ht hn' one_ne_zero) (crown_ne hq hn' one_ne_zero)] at hb
  have edge : secScore n (1/root n) 1 = 1+(root n).re := by
    simpa only [div_mul_cancel₀ _ (sec_root_ne n)] using
      secScore_right (n := n) (one_div_ne_zero (sec_root_ne n))
  have hb := bound 1 h1 (secScore_left one_ne_zero)
  have he : secScore n 1 p = secScore n (1/root n) p :=
    le_antisymm (bound _ hr' edge x hx _ h1) (hb x hx _ hr')
  have hp : (p.re:ℂ) = p := by
    apply conj_eq_iff_re.mp
    apply conj_eq_iff_im.mpr
    have hd := secScore_diff n 1 p
    rw [he,sub_self,div_one] at hd
    have hzero := (mul_eq_zero.mp hd.symm).resolve_right (sec_root_im_pos hn).ne'
    exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero
  have hcp : conj c = c := by
    rw [show c = 1-p by rw [← hv,add_sub_cancel_right],map_sub,map_one,
      conj_eq_iff_re.mpr hp]
  have ha : secScore n 1 p = p.re * (1+(root n).re) := by
    have hmul : p = p.re • (1:ℂ) := by rw [real_smul,mul_one,hp]
    calc
      _ = secScore n 1 (p.re • (1:ℂ)) := congrArg _ hmul
      _ = _ := by rw [map_smul,secScore_left one_ne_zero,smul_eq_mul]
  have control (y) (hy : y ∈ P) := support_radius hn (u*y) p.re
    (fun q hq => (hb y hy q hq).trans_eq ha)
  rintro _ ⟨y,hy,rfl⟩
  rw [map_add,hcp]
  by_cases hp0 : p = 0
  · have hy0 := (control y hy).1
    rw [hp0,zero_re] at hy0
    have heq := norm_eq_zero.mp (le_antisymm hy0 (norm_nonneg _))
    exact ⟨y,hy,by simp [heq]⟩
  have hm : conj x ∈ P := h.mirror hn' ▸ mem_image_of_mem conj hx
  obtain ⟨q,hq,hqp⟩ := (control _ hm).2 (by
    rw [norm_mul,norm_conj,← norm_mul]
    exact re_le_norm p)
  rw [hp] at hqp
  have hxx : u*x = conj u * conj x := by
    rw [← map_mul]
    exact (conj_eq_iff_re.mpr hp).symm
  have hnx : conj x ≠ 0 := conj_ne (right_ne_zero_of_mul hp0)
  have hu : u = q*conj u := mul_right_cancel₀ hnx (by
    rw [mul_assoc,← hxx,mul_comm q]
    exact hqp)
  have hm' : conj y ∈ P := h.mirror hn' ▸ mem_image_of_mem conj hy
  refine ⟨(1/q)*conj y,h.mul (crown_div one_ne_zero h1 hq) hn' hm',?_⟩
  dsimp
  have hq' := crown_ne hq hn' one_ne_zero
  have hcoef : u*(1/q) = conj u := by
    rw [← mul_div_assoc,mul_one,div_eq_iff hq',mul_comm]
    exact hu
  rw [map_mul,← mul_assoc,hcoef]

/-- A corner of a moved copy of a dihedrally invariant region determines
a surviving reflection symmetry. -/
theorem Stable.corner (h : Stable n P) (hn : 3 ≤ n) (f : Iso)
    (hs : f '' P ⊆ frame n 1) (hv : (1:ℂ) ∈ f '' P) :
    conj '' (f '' P) = f '' P := by
  obtain ⟨u,b,hf⟩ := iso_form f
  have he : f '' P = (fun y => f 0 + u*y) '' P := by
    cases b
    · exact congrArg (fun g : ℂ → ℂ => g '' P) (funext hf)
    · have eq : ⇑f = (fun y => f 0 + u*y) ∘ conj := funext hf
      exact (congrArg (fun g : ℂ → ℂ => g '' P) eq).trans (by
        rw [image_comp,h.mirror (by omega)])
  rw [he] at hs hv ⊢
  have hm := corner_image hn h (f 0) u hs hv
  exact Subset.antisymm (image_subset_iff.mpr hm)
    (fun z hz => ⟨conj z,hm z hz,conj_conj z⟩)

/-- If the invariant region already contains one outer vertex, it
contains the entire crown. No distinct congruent copy then fits. -/
theorem Stable.unique (h : Stable n P) (hn : 3 ≤ n) (hp : (1:ℂ) ∈ P)
    (g : Iso) (hs : g '' P ⊆ frame n 1) : g '' P = P := by
  have hn' : 0 < n := by omega
  obtain ⟨a,ha⟩ := exists_far hn' (g.symm 0)
  have hm : a ∈ P := by simpa using h.mul ha.vertex hn' hp
  have hx := hs (mem_image_of_mem g hm)
  have hd : ‖a-g.symm 0‖ ≤ 1 := by
    rw [← dist_eq_norm,← g.dist_eq,IsometryEquiv.apply_symm_apply,dist_zero_right]
    exact frame_norm_le hn' hx
  have hz : g.symm 0 = 0 := by
    have hb := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [Complex.sq_norm,normSq_sub,← Complex.sq_norm a,crown_unit hn' norm_one ha.vertex] at hb
    exact normSq_eq_zero.mp (le_antisymm (by linarith [ha.nonpos hn]) (normSq_nonneg _))
  have hg : g 0 = 0 := by simpa using congrArg g hz.symm
  have hnorm : ‖g a‖ = 1 := by
    rw [← dist_zero_right,← hg,g.dist_eq,dist_zero_right]
    exact crown_unit hn' norm_one ha.vertex
  exact h g (crown_motion hn' g hg ha.vertex (unit_crown hn' hx hnorm))

end Poly.OrbitGroups
