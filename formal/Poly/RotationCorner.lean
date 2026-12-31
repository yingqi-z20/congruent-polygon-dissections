module

public import Poly.RotationBasic
public import Poly.Scaling

@[expose] public section

/-! At equality in the rotational order bound, the orbit of an occupied
vertex already generates the entire convex hull. The radius is independent
of the vertex or the choice of a piece. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex OrbitGroups

variable {n k : ℕ} {P : Set ℂ} {c v : ℂ} {w : ℝ}

def Radius (P : Set ℂ) (c : ℂ) (w : ℝ) : Prop :=
  (∀ z ∈ P, dist z c ≤ w) ∧ ∃ z ∈ P, dist z c = w

theorem Radius.unique {s : ℝ} (h : Radius P c w) (h' : Radius P c s) : w = s := by
  obtain ⟨z,hz,he⟩ := h.2
  obtain ⟨y,hy,he'⟩ := h'.2
  exact le_antisymm (he ▸ h'.1 z hz) (he' ▸ h.1 y hy)

theorem Radius.image (h : Radius P c w) (g : Iso) : Radius (g '' P) (g c) w := by
  obtain ⟨z,hz,he⟩ := h.2
  refine ⟨?_, _, mem_image_of_mem g hz, (g.dist_eq _ _).trans he⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (g.dist_eq _ _).trans_le (h.1 x hx)

/-- The linear size parameter w multiplies the outer circumradius.
The hull at the vertex v is the homothety with centre v and ratio w. -/
structure AtCorner (n : ℕ) (P : Set ℂ) (c v : ℂ) (w : ℝ) : Prop where
  pos : 0 < w
  le_one : w ≤ 1
  radius : Radius P c w
  center : c = (1-(w:ℂ))*v
  vertices : ∀ q ∈ crown n 1, c + (w:ℂ)*q ∈ P
  hull : convexHull ℝ P = IsometryEquiv.addLeft c '' frame n w

private theorem le_unit (hn : 3 ≤ n) (hv : v ∈ crown n 1) (hp : v-c = (w:ℂ)*v)
    (hf : c + root n * (v-c) ∈ frame n 1) : w ≤ 1 := by
  have hn' : 0 < n := by omega
  have hv' := crown_ne hv hn' one_ne_zero
  have hr := sec_root_ne n
  have hx := next_mem hv hn'
  have hne : v ≠ v*root n := by
    intro he
    have he' : (1:ℂ) = root n := mul_left_cancel₀ hv' (by rw [mul_one]; exact he)
    exact (sec_root_re_bounds hn).2.ne (by rw [← he',one_re])
  have hne' : v ≠ v*root n*root n := by
    intro he
    have he' : (1:ℂ) = root n * root n := mul_left_cancel₀ hv' (by
      rw [mul_one,← mul_assoc]; exact he)
    have he'' : (root n)⁻¹ = root n := by
      apply mul_left_cancel₀ hr
      rw [mul_inv_cancel₀ hr]
      exact he'
    rw [inv_eq_conj (show ‖root n‖ = 1 from cis_norm _)] at he''
    exact (sec_root_im_pos hn).ne' (conj_eq_iff_im.mp he'')
  have hstrict := secScore_strict hn hx hv hne hne'
  have hb := secScore_bound hn hx hf
  have heq : c + root n * (v-c) = v + w • (v*root n-v) := by
    rw [hp,real_smul]
    linear_combination -hp
  rw [heq,map_add,map_smul,map_sub,smul_eq_mul,secScore_left (mul_ne_zero hv' hr)] at hb
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hstrict)).mp
  linarith only [hb]

private theorem atCorner_of_control (hn : 3 ≤ n) (h : Symmetric n c P)
    (ht : (interior P).Nonempty) (hs : P ⊆ frame n 1) (hv : v ∈ crown n 1) (hm : v ∈ P)
    (hp : v-c = (w:ℂ)*v)
    (hb : ∀ y ∈ P, ‖y-c‖ ≤ w ∧ (0 < w → (y-c)/(w:ℂ) ∈ frame n 1)) : AtCorner n P c v w := by
  have hn' : 0 < n := by omega
  have hv' := crown_ne hv hn' one_ne_zero
  have hpos : 0 < w := by
    by_contra! hw
    have hsub : P ⊆ {c} := by
      intro z hz
      exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hb _ hz).1.trans hw))
    have he := ht.mono (interior_mono hsub)
    rw [interior_singleton] at he
    exact not_nonempty_empty he
  have hw := ofReal_ne_zero.mpr hpos.ne'
  have hverts (q) (hq : q ∈ crown n 1) : c + (w:ℂ)*q ∈ P := by
    have he := h _ (crown_div one_ne_zero hq hv) _ hm
    rw [hp, show q/v*((w:ℂ)*v) = w*q by field_simp] at he
    exact he
  refine ⟨hpos,le_unit hn hv hp (hs (h _ (root_mem hn') _ hm)),
    ⟨fun z hz => by rw [dist_eq_norm]; exact (hb _ hz).1, v,hm,?_⟩,?_,hverts,?_⟩
  · rw [dist_eq_norm,hp,norm_mul,crown_unit hn' norm_one hv,mul_one,Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  · linear_combination -hp
  · rw [frame,iso_hull]
    apply Subset.antisymm
    · apply convexHull_min _ (convex_convexHull _ _)
      rw [← iso_hull,← frame,← scale_frame n hw]
      intro z hz
      exact ⟨z-c,⟨_,(hb z hz).2 hpos,mul_div_cancel₀ _ hw⟩,add_sub_cancel _ _⟩
    · apply convexHull_mono
      rintro _ ⟨z,hz,rfl⟩
      have he := hverts _ (crown_div hw hz (show (w:ℂ) ∈ crown n (w:ℂ) from rfl))
      rwa [mul_div_cancel₀ _ hw] at he

/-- A copy at a corner has a vertex-aligned regular hull. -/
theorem Symmetric.corner (h : Symmetric n c P) (hn : 3 ≤ n)
    (ht : (interior P).Nonempty) (hs : P ⊆ frame n 1)
    (hv : v ∈ crown n 1) (hm : v ∈ P) : ∃ w : ℝ, AtCorner n P c v w := by
  have hn' : 0 < n := by omega
  have hv' := crown_ne hv hn' one_ne_zero
  have hr := crown_div one_ne_zero hv (root_mem hn')
  have bound (t : ℂ) (ht : t ∈ crown n 1) (ht' : secScore n t v = 1+(root n).re)
      (y : ℂ) (hy : y ∈ P) (q : ℂ) (hq : q ∈ crown n 1) :
      secScore n q (y-c) ≤ secScore n t (v-c) := by
    have hb := secScore_bound hn ht (hs (h _ (crown_div one_ne_zero ht hq) _ hy))
    rw [← ht',map_add,rotate_score n (crown_ne ht hn' one_ne_zero)
      (crown_ne hq hn' one_ne_zero)] at hb
    rw [map_sub (secScore n t),le_sub_iff_add_le']
    exact hb
  have edge : secScore n (v/root n) v = 1+(root n).re := by
    simpa only [div_mul_cancel₀ _ (sec_root_ne n)] using
      secScore_right (n := n) (div_ne_zero hv' (sec_root_ne n))
  have hb := bound v hv (secScore_left hv')
  have he : secScore n v (v-c) = secScore n (v/root n) (v-c) :=
    le_antisymm (bound _ hr edge _ hm _ hv) (hb _ hm _ hr)
  let w := ((v-c)/v).re
  have hp : v-c = (w:ℂ)*v := by
    have hd := secScore_diff n v (v-c)
    rw [he,sub_self] at hd
    have hz := (mul_eq_zero.mp hd.symm).resolve_right (sec_root_im_pos hn).ne'
    have hw : (w:ℂ) = (v-c)/v := conj_eq_iff_re.mp
      (conj_eq_iff_im.mpr ((mul_eq_zero.mp hz).resolve_left two_ne_zero))
    rw [hw, div_mul_cancel₀ _ hv']
  refine ⟨w,atCorner_of_control hn h ht hs hv hm hp ?_⟩
  intro y hy
  apply support_polygon hn
  intro q hq
  apply (hb y hy q hq).trans_eq
  rw [hp,← real_smul,map_smul,smul_eq_mul,secScore_left hv']

end Poly.Rotation
