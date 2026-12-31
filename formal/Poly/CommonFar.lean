module

public import Poly.CommonBasic
public import Poly.Sector

@[expose] public section

/-! The farthest vertices from a given point and the corresponding axes.
We only need a supporting line perpendicular to the position vector of
the point. In particular there is no need to order or label the vertices. -/

noncomputable section
namespace Poly.Common
open Set Hepta Complex
open scoped ComplexConjugate
variable {n : ℕ} {d a b z : ℂ}

theorem conj_ne {w : ℂ} (hw : w ≠ 0) : conj w ≠ 0 :=
  (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hw

/-- Reflection in the line through the origin and d. -/
def axis (d : ℂ) (hd : d ≠ 0) : Iso :=
  let u : Circle := ⟨d / conj d, by
    change d / conj d ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hd)]⟩
  conjLIE.toIsometryEquiv.trans (rotation u).toIsometryEquiv

theorem axis_apply (hd : d ≠ 0) (z : ℂ) : axis d hd z = d / conj d * conj z := rfl
@[simp] theorem axis_zero (hd : d ≠ 0) : axis d hd 0 = 0 := by simp [axis_apply]
@[simp] theorem axis_self (hd : d ≠ 0) : axis d hd d = d := div_mul_cancel₀ d (conj_ne hd)
@[simp] theorem axis_twice (hd : d ≠ 0) (z : ℂ) : axis d hd (axis d hd z) = z := by
  rw [axis_apply, axis_apply, map_mul, map_div₀, conj_conj, conj_conj]
  have hd' := conj_ne hd
  field_simp

theorem vertex_axis (hn : 0 < n) (ha : a ∈ crown n 1) :
    axis a (crown_ne ha hn one_ne_zero) '' frame n 1 = frame n 1 :=
  crown_motion hn _ (axis_zero _) ha (by simpa only [axis_self] using ha)

/-- A farthest vertex is allowed to tie with another one. -/
structure Far (n : ℕ) (d a : ℂ) : Prop where
  vertex : a ∈ crown n 1
  bound : ∀ b ∈ crown n 1, ‖b - d‖ ≤ ‖a - d‖

theorem exists_far (hn : 0 < n) (d : ℂ) : ∃ a, Far n d a := by
  obtain ⟨a, ha, h⟩ := Set.exists_max_image _ (fun z => ‖z - d‖)
    (crown_finite hn) (show (crown n 1).Nonempty from ⟨1, rfl⟩)
  exact ⟨a, ha, h⟩

namespace Far

theorem mem (ha : Far n d a) : a ∈ frame n 1 := subset_convexHull ℝ _ ha.vertex

theorem transport (ha : Far n d a) (hn : 0 < n) (g : Iso) (hg : g d = d)
    (hm : g a ∈ frame n 1) : Far n d (g a) := by
  have he : ‖g a - d‖ = ‖a - d‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← g.dist_eq a d, hg]
  have hb (z) (hz : z ∈ crown n 1) : ‖z - d‖ ≤ ‖g a - d‖ := he ▸ ha.bound z hz
  exact ⟨distance_crown hn d hm hb, hb⟩

/-- All points of the polygon lie in the half-plane through a with normal d. -/
theorem support (ha : Far n d a) (hn : 0 < n) (hz : z ∈ frame n 1) :
    (a * conj d).re ≤ (z * conj d).re := by
  let f := reCLM.toLinearMap.comp (LinearMap.mulRight ℝ (conj d))
  have hs : crown n 1 ⊆ {w | f a ≤ f w} := by
    intro w hw
    change (a * conj d).re ≤ (w * conj d).re
    have he := pow_le_pow_left₀ (norm_nonneg _) (ha.bound w hw) 2
    rw [Complex.sq_norm, Complex.sq_norm, normSq_sub, normSq_sub,
      ← Complex.sq_norm a, ← Complex.sq_norm w, crown_unit hn norm_one ha.vertex,
      crown_unit hn norm_one hw] at he
    linarith
  exact convexHull_min hs (convex_halfSpace_ge f.isLinear _) hz

theorem nonpos (ha : Far n d a) (hn : 3 ≤ n) : (a * conj d).re ≤ 0 := by
  simpa using ha.support (by omega) (sec_origin_mem hn)

theorem ne (ha : Far n d a) (hn : 3 ≤ n) : d ≠ a := by
  rintro rfl
  have h := ha.nonpos hn
  rw [mul_conj, ofReal_re, ← Complex.sq_norm,
    crown_unit (by omega) norm_one ha.vertex] at h
  norm_num at h

/-- Outside the centre there are at most two farthest points, interchanged
by reflection in the line through d and the centre. -/
theorem eq_or_axis (ha : Far n d a) (hb : Far n d b) (hn : 0 < n) (hd : d ≠ 0) :
    b = a ∨ b = axis d hd a := by
  have hr := le_antisymm (hb.support hn ha.mem) (ha.support hn hb.mem)
  have hs : normSq (b * conj d) = normSq (a * conj d) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, norm_mul, norm_mul,
      crown_unit hn norm_one ha.vertex, crown_unit hn norm_one hb.vertex]
  rw [normSq_apply, normSq_apply, hr, add_right_inj] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using hs :
      (b * conj d).im^2 = (a * conj d).im^2) with h | h
  · exact .inl (mul_right_cancel₀ (conj_ne hd) (Complex.ext hr h))
  right
  have hconj : b * conj d = conj (a * conj d) := by
    apply Complex.ext <;> simp only [conj_re, conj_im, hr, h]
  rw [map_mul, conj_conj, mul_comm (conj a)] at hconj
  rw [axis_apply, div_mul_eq_mul_div]
  exact (eq_div_iff (conj_ne hd)).mpr hconj

end Far

/-- A symmetry of the polygon fixes its centre. Only surjectivity on the frame
and the unit circumradius are used. -/
theorem center_fixed (hn : 3 ≤ n) (g : Iso) (hg : g '' frame n 1 = frame n 1) :
    g 0 = 0 := by
  have hn' : 0 < n := by omega
  obtain ⟨a, ha⟩ := exists_far hn' (g 0)
  have hs : crown n 1 ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (crown_unit hn' norm_one hz).le
  have hm := ha.mem
  rw [← hg] at hm
  obtain ⟨z, hz, he⟩ := hm
  have hu : ‖a - g 0‖ ≤ 1 := by
    rw [← dist_eq_norm, ← he, g.dist_eq]
    exact convexHull_min hs (convex_closedBall _ _) hz
  have hh := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm a, crown_unit hn' norm_one ha.vertex] at hh
  exact normSq_eq_zero.mp (le_antisymm (by linarith only [ha.nonpos hn, hh]) (normSq_nonneg _))

end Poly.Common
