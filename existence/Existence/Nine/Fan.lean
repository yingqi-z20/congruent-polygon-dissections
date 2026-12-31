module

public import Existence.Nine.FanBase
public import Existence.Nine.Generic

/-! Geometry of each chamber word. The fan identity is pointwise on the
common domain D. A zero-weight certificate gives a separating half-plane
for the outer boundary, or all nine inner half-planes. -/

@[expose] public section
noncomputable section

namespace Existence.Nine
open Poly.Winding Complex DihedralGroup Table

namespace Fan

theorem det_pos {a b : Z6} (h : detPos a b = true) : 0 < det a.eval b.eval := by
  have hv := Z6.re_pos h
  rw [Z6.eval_neg, Z6.eval_mul, Z6.eval_mul, Z6.eval_bar, neg_re, mul_re, Vz_re,
    zero_mul, zero_sub, neg_neg, mul_im, conj_im, conj_re, neg_mul, ← sub_eq_add_neg] at hv
  exact pos_of_mul_pos_right hv Vz_im.le

theorem fan_pos {x k : ℕ} (h : fanOK x k = true) :
    0 < det (point x k - point x 0) (point x (k+1) - point x 0) := by
  have h' := det_pos h
  simp only [Z6.eval_sub] at h'
  unfold point
  rw [← sub_div, ← sub_div]
  simp only [det,div_ofNat_re,div_ofNat_im] at h' ⊢
  linarith

theorem triangle_image {y a b c u : ℂ} (hy : y ∈ D)
    (ha : a ∈ Kset) (hb : b ∈ Kset) (hc : c ∈ Kset) (hu : u ∈ Kset)
    (hp : 0 < det (b-a) (c-a)) (m : H) :
    let p := fun x => gf m (x+u)
    sgn m * (edge y (p a) (p b) + edge y (p b) (p c) + edge y (p c) (p a)) =
      ind (tri a b c) (gf m⁻¹ y - u) := by
  have A := gf_mem m (Kset.add_mem ha hu)
  have B := gf_mem m (Kset.add_mem hb hu)
  have C := gf_mem m (Kset.add_mem hc hu)
  dsimp only
  rw [edge_signed m _ _ _ _ _ (good_D hy A B C) (good_D hy A C B)]
  · rw [ind, ind, move_tri]
  · rw [← gf_sub, ← gf_sub, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
      det_gf, ← mul_assoc, show (sgn m : ℝ) * (sgn m : ℝ) = 1 by cases m <;> simp [sgn], one_mul]
    exact hp

theorem point_of_mass {x : ℕ} {y : ℂ} (hm : 0 < mass x y) :
    ∃ k < wM x - 2, y ∈ tri (point x 0) (point x (k+1)) (point x (k+2)) := by
  by_contra! hn
  apply hm.ne'
  exact Finset.sum_eq_zero fun i hi => by simp [ind,hn i (Finset.mem_range.mp hi)]

theorem mass_le {x : ℕ} {y : ℂ} (hm : 0 < mass x y) (t r : ℂ) (q : ℝ)
    (h : ∀ i < wM x, (r * (point x i + t)).re ≤ q) :
    (r * (y+t)).re ≤ q := by
  obtain ⟨k,hk,hmem⟩ := point_of_mass hm
  exact half_plane _ _ _ _ _ _ _ hmem (h _ (by omega)) (h _ (by omega)) (h _ (by omega))

theorem rot_D {z : ℂ} (hz : z ∈ D) (k : ℕ) : U^k * z ∈ D := by
  simpa only [gf, ZMod.val_natCast, U_pow_mod] using (gf_D (r (k : ZMod 9)) z).mpr hz

private theorem scale_re (a t : Z6) (k : ℕ) :
    (U ^ k * (a.eval / 18 + t.eval / 18)).re =
      ((Z6.rot k (Z6.add a t)).eval).re / 18 := by
  rw [Z6.eval_rot, Z6.eval_add, ← add_div, ← mul_div_assoc, div_ofNat_re]

theorem inner {a t : Z6} {k : ℕ}
    (h : Z6.nonposTest (Z6.sub (Z6.rot k (a.add t)) Cz) = true) :
    (U ^ k * (a.eval / 18 + t.eval / 18)).re ≤ cr := by
  rw [scale_re]
  have hv := Z6.re_nonpos h
  rw [Z6.eval_sub, sub_re, Cz_eval, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hv
  rw [show (18 : ℂ).re = 18 by norm_num] at hv
  linarith

theorem outer {a t : Z6} {k : ℕ}
    (h : Z6.nonposTest (Z6.add (Z6.rot k (a.add t)) (Z6.smul 2 Cz)) = true) :
    (U ^ k * (a.eval / 18 + t.eval / 18)).re ≤ -(2 * cr) := by
  rw [scale_re]
  have hv := Z6.re_nonpos h
  rw [Z6.eval_add, add_re, Z6.eval_smul, Cz_eval,
    show ((↑(2:ℕ) : ℂ) * (18 * (cr:ℂ))).re = 36 * cr by norm_num; ring] at hv
  linarith

end Fan

theorem edges_mass {x : ℕ} (h : shapeOK x = true) (tr : Z6) {y : ℂ} (hy : y ∈ D) :
    edges x tr y = ∑ m : H, mass x (gf m⁻¹ y - tr.eval / 18) := by
  rw [Fan.edges_fold h tr y]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact Fan.triangle_image hy (point_mem x 0) (point_mem x (i+1)) (point_mem x (i+2))
    (Kset.div_mem (eval_mem tr) (ofNat_mem Kset 18))
    (Fan.fan_pos ((Fan.shape_spec h).2.2.2 i (Finset.mem_range.mp hi))) m

theorem zero_illegal {x w l : ℕ} (hz : zeroOK x w l = true) {y : ℂ} (hy : y ∈ D)
    (hm : 0 < mass x y) : y + (labelV l).eval / 18 ∉ Y := by
  rintro ⟨hout,hin⟩
  have hD := add_D hy (Kset.div_mem (eval_mem (labelV l)) (ofNat_mem Kset 18))
  simp only [zeroOK, Bool.cond_eq_ite, Nat.beq_eq] at hz
  split at hz
  · obtain ⟨k,hk,hc⟩ := hin
    have hle := Fan.mass_le hm ((labelV l).eval / 18) (U^k) cr fun i hi =>
      Fan.inner (Fan.allBelow_spec (Fan.allBelow_spec hz hi) hk)
    exact re_ne_D (Fan.rot_D hD k) cr_mem (hle.antisymm hc)
  · simp only [Bool.and_eq_true, Nat.ble_eq] at hz
    let k := Nat.sub (wZ w l) 1
    have hk : k < 9 := by change wZ w l - 1 < 9; omega
    have hle := Fan.mass_le hm ((labelV l).eval / 18) (U^k) (-(2 * cr)) fun i hi =>
      Fan.outer (Fan.allBelow_spec hz.2 hi)
    have heq := hle.antisymm (hout k hk)
    exact re_ne_D (Fan.rot_D hD k) (Kset.neg_mem (Kset.mul_mem (ofNat_mem Kset 2) cr_mem))
      (by rw [heq]; simp)

end Existence.Nine
