module

public import Poly.CommonFar

@[expose] public section

/-! A local obstruction at a farthest vertex. If there are two farthest
vertices a,b, reflect the ray ab in ad and then in the radial axis of a.
Its image points strictly out of the supporting half-plane at a. This
replaces an appeal to equality of local sector angles by an inequality. -/

noncomputable section
namespace Poly.Common
open Set Hepta Complex
open scoped ComplexConjugate
variable {n : ℕ} {d a b : ℂ} {g : Iso}

/-- Isometries fixing two distinct points. -/
theorem fixed_pair (hda : d ≠ a) (hg : g d = d) (ha : g a = a) :
    g = IsometryEquiv.refl ℂ ∨
      ∀ z, g z - a = axis (d - a) (sub_ne_zero.mpr hda) (z - a) := by
  obtain ⟨u, e, h⟩ := iso_form g
  have he (z) : g z - a = u * (if e then conj (z - a) else z - a) := by
    have he' : g z - g a = u * (if e then conj (z - a) else z - a) := by
      rw [h z, h a]
      cases e <;> simp [mul_sub]
    rwa [ha] at he'
  have hu := he d
  rw [hg] at hu
  cases e
  · left
    have hu1 : (u : ℂ) = 1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hda)
      rwa [one_mul, eq_comm]
    refine IsometryEquiv.ext fun z => sub_left_inj.mp (show g z - a = z - a from ?_)
    simpa only [hu1, one_mul, Bool.false_eq_true, ite_false] using he z
  · right
    have hu' : (u : ℂ) = (d - a) / conj (d - a) :=
      (eq_div_iff (conj_ne (sub_ne_zero.mpr hda))).mpr hu.symm
    exact fun z => by simpa only [hu', ite_true, axis_apply] using he z

theorem fixed_center (hd : d ≠ 0) (hg : g d = d) (h0 : g 0 = 0) :
    g = IsometryEquiv.refl ℂ ∨ g = axis d hd := by
  refine (fixed_pair hd hg h0).imp_right fun h => IsometryEquiv.ext fun z => ?_
  simpa only [sub_zero, axis_apply] using h z

theorem fixed_pair_unique (hda : d ≠ a) (hg : g d = d) (ha : g a = a)
    (hne : g ≠ IsometryEquiv.refl ℂ) (f : Iso) (hf : f d = d) (ha' : f a = a) :
    f = IsometryEquiv.refl ℂ ∨ f = g := by
  have h := (fixed_pair hda hg ha).resolve_left hne
  exact (fixed_pair hda hf ha').imp_right fun h' =>
    IsometryEquiv.ext fun z => sub_left_inj.mp ((h' z).trans (h z).symm)

theorem fixed_pair_twice (hda : d ≠ a) (hg : g d = d) (ha : g a = a) (z : ℂ) :
    g (g z) = z := by
  rcases fixed_pair hda hg ha with h | h
  · rw [h]; rfl
  exact sub_left_inj.mp (show g (g z) - a = z - a by rw [h, h, axis_twice])

private theorem drop (w : ℂ) (hr : w.re < 1) (hi : w.im ≠ 0) :
    (conj (w - 1) / (w - 1) * (w - conj w)).re < 0 := by
  have h : (conj (w - 1) / (w - 1) * (w - conj w)).re =
      -(4 * (1 - w.re) * w.im^2) / normSq (w - 1) := by
    rw [mul_re, div_re, div_im]
    simp only [sub_re, sub_im, one_re, one_im, conj_re, conj_im]
    ring
  have hne : w ≠ 1 := by rintro rfl; simp at hr
  rw [h]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos
    (mul_pos (by norm_num) (sub_pos.mpr hr)) (sq_pos_of_ne_zero hi)))
    (normSq_pos.mpr (sub_ne_zero.mpr hne))

/-- Only one positive length of the ray from a towards b is needed. The
length is arbitrary, so this lemma applies to pieces of any local size. -/
theorem Far.tangent (ha : Far n d a) (hb : Far n d b) (hn : 3 ≤ n) (hd : d ≠ 0)
    (hba : b ≠ a) (hg : g d = d) (hga : g a = a) {t : ℝ} (ht : 0 < t)
    (hz : g (a + t • (b - a)) ∈ frame n 1) : g = IsometryEquiv.refl ℂ := by
  by_contra hne
  have hn' : 0 < n := by omega
  have ha0 := crown_ne ha.vertex hn' one_ne_zero
  have hda := sub_ne_zero.mpr (ha.ne hn)
  have hf := (fixed_pair (ha.ne hn) hg hga).resolve_left hne
  have haxis := (ha.eq_or_axis hb hn' hd).resolve_left hba
  let w := d / a
  have hw : w = d * conj a := by rw [show w = d / a from rfl, div_eq_mul_inv,
    inv_eq_conj (crown_unit hn' norm_one ha.vertex)]
  have hw' : conj w = a * conj d := by rw [hw, map_mul, conj_conj, mul_comm]
  have htgt : (b - a) * conj d = w - conj w := by
    rw [sub_mul, haxis, axis_apply, mul_right_comm, div_mul_cancel₀ _ (conj_ne hd), hw', hw]
  have him : w.im ≠ 0 := by
    intro hi
    rw [conj_eq_iff_im.mpr hi, sub_self] at htgt
    exact mul_ne_zero (sub_ne_zero.mpr hba) (conj_ne hd) htgt
  have hr : w.re < 1 := by
    rw [← conj_re w, hw']
    exact (ha.nonpos hn).trans_lt zero_lt_one
  have hw1 : w - 1 = (d - a) / a := by rw [sub_div, div_self ha0]
  have hratio : a / conj a * (conj (d - a) / (d - a)) = conj (w - 1) / (w - 1) := by
    rw [hw1, map_div₀]
    have ha0' := conj_ne ha0
    field_simp
  let z := a + t • (b - a)
  let S := axis a ha0
  have hmove : (S (g z) - a) * conj d =
      (t : ℂ) * (conj (w - 1) / (w - 1) * (w - conj w)) := by
    calc
      _ = a / conj a * conj (g z - a) * conj d := by
        rw [map_sub, mul_sub, div_mul_cancel₀ _ (conj_ne ha0)]
        rfl
      _ = (t : ℂ) * (a / conj a * (conj (d - a) / (d - a)) * ((b - a) * conj d)) := by
        rw [hf, axis_apply, map_mul, map_div₀, conj_conj, conj_conj]
        dsimp only [z]
        rw [add_sub_cancel_left, real_smul]
        ring
      _ = _ := by rw [hratio, htgt]
  have hmem : S (g z) ∈ frame n 1 := by
    have h : S (g z) ∈ S '' frame n 1 := mem_image_of_mem S hz
    rwa [show S '' frame n 1 = frame n 1 from vertex_axis hn' ha.vertex] at h
  have hle := ha.support hn' hmem
  have hgt : ((S (g z) - a) * conj d).re < 0 := by
    rw [hmove, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg ht (drop w hr him)
  rw [sub_mul, sub_re, sub_neg] at hgt
  exact hgt.not_ge hle

end Poly.Common
