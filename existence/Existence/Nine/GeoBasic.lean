module

public import Existence.Nine.Generic
public import Poly.Fundamental

/-! The 20-degree chamber and its two bounding rays. -/
@[expose] public section
noncomputable section

namespace Existence.Nine
open Poly.Winding Complex DihedralGroup Set
open scoped ComplexConjugate

namespace Geo

def e : ℂ := -(U ^ 5)

theorem e_cis : e = Hepta.cis (Real.pi / 9) := by
  rw [e, U, Hepta.root_pow, Hepta.step]
  norm_num
  rw [show 5 * (2 * Real.pi / 9) = Real.pi / 9 + Real.pi by ring, Hepta.cis_add]
  simp [Hepta.cis]

theorem e_re : e.re = cr := by
  rw [e_cis, Hepta.cis, exp_ofReal_mul_I_re, cr]

theorem e_im : 0 < e.im := by
  rw [e_cis, Hepta.cis, exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem cr_half : 1 / 2 < cr := by
  rw [cr, ← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem cr_pos : 0 < cr := by linarith [cr_half]

theorem cr_lt : cr < 1 := by
  rw [cr, ← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by positivity)

theorem circle : cr ^ 2 + e.im ^ 2 = 1 := by
  rw [← e_re, e_cis, Hepta.cis, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  exact Real.cos_sq_add_sin_sq _

theorem e_bar : conj e = -(U ^ 4) := by
  rw [e, map_neg]
  congr 1
  apply mul_right_cancel₀ (pow_ne_zero 5 U_ne_zero)
  rw [conj_U_pow, ← pow_add, U_pow_nine]

theorem e_sq : e ^ 2 = U := by
  rw [e, neg_sq, ← pow_mul]
  change U ^ (9+1) = _
  rw [pow_succ, U_pow_nine, one_mul]

theorem outer : 1 + U = (2:ℂ) * cr * e := by
  have h : (2:ℂ) * cr = e + conj e := by rw [← e_re, add_conj]; push_cast; rfl
  rw [h, add_mul, ← sq, e_sq, mul_comm (conj e), mul_conj, normSq_eq_norm_sq, e_cis,
    Hepta.cis_norm, one_pow, ofReal_one, add_comm]

theorem mid_eq : mid = (cr:ℂ) * e := by
  rw [mid, outer]
  ring

def wedge (x : ℂ) : Prop := 0 ≤ x.im ∧ 0 ≤ det x e

def proj (x : ℂ) := (conj e * x).re

theorem proj_eq (x : ℂ) : proj x = cr * x.re + e.im * x.im := by
  rw [proj, mul_re, conj_re, e_re, conj_im]
  ring

theorem proj_rot (x : ℂ) : proj x = -(U ^ 4 * x).re := by
  rw [proj, e_bar, neg_mul, neg_re]

theorem mul_one_det (x : ℂ) : det 1 x = x.im := by simp [det]

theorem pos_Wt : 0 < det (1 - 0) (mid - 0) := by
  rw [sub_zero, sub_zero, mul_one_det, mid_eq]
  simpa [mul_im] using mul_pos cr_pos e_im

theorem mem_Wt {x : ℂ} : x ∈ Wt ↔ wedge x ∧ proj x ≤ cr := by
  have h₁ : det (mid - 1) (x - 1) = e.im * (cr - proj x) := by
    rw [proj_eq, mid_eq]
    simp only [det, sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, e_re]
    linear_combination x.im * circle
  have h₂ : det (0-mid) (x-mid) = cr * det x e := by
    rw [mid_eq]
    simp only [det, sub_re, sub_im, zero_re, zero_im, mul_re, mul_im, ofReal_re, ofReal_im, e_re]
    ring
  rw [Wt, mem_tri pos_Wt, h₁, h₂, sub_zero, sub_zero, mul_one_det,
    mul_nonneg_iff_of_pos_left e_im, sub_nonneg, mul_nonneg_iff_of_pos_left cr_pos]
  unfold wedge
  tauto

theorem pos_W2 : 0 < det (2 - 0) ((1 + U) - 0) := by
  rw [sub_zero, sub_zero]
  norm_num [det]
  exact Poly.sec_root_im_pos (n := 9) (by decide)

theorem W2_mem {x : ℂ} : x ∈ W2 ↔ x / 2 ∈ Wt := by
  have he : LinearMap.mulLeft ℝ (2:ℂ) '' Wt = W2 := by
    rw [Wt, tri, LinearMap.image_convexHull]
    simp [W2, tri, image_insert_eq, mid, mul_div_cancel₀]
  rw [← he]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · exact fun h => ⟨_, h, mul_div_cancel₀ _ two_ne_zero⟩

theorem mem_W2 {x : ℂ} : x ∈ W2 ↔ wedge x ∧ proj x ≤ 2 * cr := by
  rw [W2_mem, mem_Wt]
  have hp : proj (x/2) = proj x / 2 := by rw [proj, proj, ← mul_div_assoc, div_ofNat_re]
  have hd : det (x/2) e = det x e / 2 := by rw [det, det, div_ofNat_re, div_ofNat_im]; ring
  rw [hp, wedge, wedge, hd, div_ofNat_im, div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm cr]
  simp only [le_div_iff₀ (by norm_num : (0:ℝ) < 2), zero_mul]

/-- Projecting the dihedral orbit onto the real axis gives the same
set of coordinates as projecting the rotations. -/
theorem orbit_re (x : ℂ) (j : H) : ∃ k : ℕ, k < 9 ∧ (gf j x).re = (U^k * x).re := by
  cases j with
  | r i => exact ⟨_, ZMod.val_lt i, rfl⟩
  | sr i =>
    refine ⟨_, ZMod.val_lt i, ?_⟩
    rw [gf, ← conj_mul_U, conj_re]

theorem orbit_rot (x : ℂ) (k : ℕ) (hk : k < 9) :
    gf (r (k : ZMod 9)) x = U^k * x := by
  rw [gf, ZMod.val_natCast, Nat.mod_eq_of_lt hk]

theorem all_rot (p : ℝ → Prop) (x : ℂ) :
    (∀ k : ℕ, k < 9 → p (U^k*x).re) ↔ ∀ h : H, p (gf h x).re := by
  constructor
  · intro h j
    obtain ⟨k,hk,he⟩ := orbit_re x j
    rw [he]
    exact h _ hk
  · intro h k hk
    rw [← orbit_rot x k hk]
    exact h _


theorem choose_wedge (x : ℂ) :
    ∃ h : H, wedge (gf h x) ∧ ∀ j : H, (gf j x).re ≤ (gf h x).re := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset H)
    (fun j => (gf j x).re) Finset.univ_nonempty
  obtain ⟨h, hh, he⟩ : ∃ h : H, 0 ≤ (gf h x).im ∧ (gf h x).re = (gf a x).re := by
    rcases le_total 0 (gf a x).im with hp|hp
    · exact ⟨a, hp, rfl⟩
    · refine ⟨sr 0 * a, ?_⟩
      rw [gf_mul]
      rw [gf]; simp [hp]
  have hm (j : H) : (gf j x).re ≤ (gf h x).re := by rw [he]; exact ha j (Finset.mem_univ _)
  refine ⟨h, ⟨hh, ?_⟩, hm⟩
  have hv := hm (sr (-1) * h)
  rw [gf_mul, gf, neg_neg, show (1:ZMod 9).val = 1 by decide, pow_one] at hv
  generalize gf h x = y at hv ⊢
  have id : y.re - (U * conj y).re = (2 * e.im) * det y e := by
    rw [← e_sq, pow_two, det]
    simp only [mul_re, mul_im, conj_re, conj_im, e_re]
    linear_combination -y.re * circle
  exact nonneg_of_mul_nonneg_right (id ▸ sub_nonneg.mpr hv) (mul_pos zero_lt_two e_im)


theorem preserves_P (h : H) {x : ℂ} (hx : x ∈ P) : gf h x ∈ P := by
  have hc : gf h '' Hepta.crown 9 1 ⊆ Hepta.crown 9 1 := by
    rintro _ ⟨z,hz,rfl⟩
    change z ^ 9 = (1:ℂ) ^ 9 at hz
    change (gf h z) ^ 9 = (1:ℂ) ^ 9
    cases h <;> simp [gf, mul_pow, ← map_pow, hz, U, Hepta.root_pow_n (by decide : 0 < 9)]
  have e : gf h '' P = convexHull ℝ (gf h '' Hepta.crown 9 1) := by
    have he : gf h = (g h).toLinearEquiv.toLinearMap := funext fun z => (g_apply h z).symm
    rw [he, P, Hepta.frame, LinearMap.image_convexHull]
  apply convexHull_mono hc
  rw [← e]
  exact mem_image_of_mem _ hx

theorem Wt_sub : Wt ⊆ P := by
  have hi : (1:ℂ) ∈ P := subset_convexHull _ (Hepta.crown 9 1) rfl
  have hu : U ∈ P := subset_convexHull _ _ (show U ∈ Hepta.crown 9 1 from
    U_pow_nine.trans (one_pow _).symm)
  have hm : mid ∈ P := by
    have hm := (convex_convexHull ℝ (Hepta.crown 9 1)).midpoint_mem hi hu
    rw [show mid = midpoint ℝ 1 U by
      rw [mid, midpoint_eq_smul_add, invOf_eq_inv, real_smul, div_eq_mul_inv,
        ofReal_inv, ofReal_ofNat, mul_comm]]
    exact hm
  apply convexHull_min _ (convex_convexHull ..)
  exact insert_subset (Poly.sec_origin_mem (by decide : 3 ≤ 9)) (insert_subset hi (singleton_subset_iff.mpr hm))


theorem lower_root (k : ℕ) (hk : k < 9) : -cr ≤ (U ^ k).re := by
  rw [U, Hepta.root_pow, Hepta.cis, exp_ofReal_mul_I_re, Hepta.step, cr]
  norm_num
  rw [← Real.cos_pi_sub]
  have hpi := Real.pi_pos
  by_cases h : k ≤ 4
  · have hb : (k:ℝ) ≤ 4 := by exact_mod_cast h
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
      (by linarith [mul_le_mul_of_nonneg_right hb hpi.le])
  · have hb : (5:ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    have hu : (k:ℝ) < 9 := by exact_mod_cast hk
    rw [← Real.cos_two_pi_sub ((k:ℝ)*(2*Real.pi/9))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [mul_lt_mul_of_pos_right hu hpi])
      (by linarith) (by linarith [mul_le_mul_of_nonneg_right hb hpi.le])

theorem lower_P {x : ℂ} (hx : x ∈ P) : -cr ≤ x.re := by
  refine convexHull_min (s := Hepta.crown 9 1) ?_ (convex_halfSpace_ge reLm.isLinear (-cr)) hx
  intro z hz
  obtain ⟨k,hk,rfl⟩ := U_prim.eq_pow_of_pow_eq_one
    (show z^9 = (1:ℂ) from Eq.trans hz (one_pow _))
  exact lower_root k hk

end Geo
open Geo

theorem norm_P {x : ℂ} (hx : x ∈ P) : ‖x‖ ≤ 1 := by
  have hc : Hepta.crown 9 1 ⊆ Metric.closedBall (0:ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Hepta.crown_unit (by decide : 0 < 9) norm_one hz).le
  simpa [Metric.mem_closedBall] using convexHull_min hc (convex_closedBall _ _) hx

theorem gf_P (h : H) (x : ℂ) : gf h x ∈ P ↔ x ∈ P :=
  ⟨fun hx => gf_inv h x ▸ preserves_P h⁻¹ hx, preserves_P h⟩

theorem mem_P (x : ℂ) : x ∈ P ↔ ∀ k : ℕ, k < 9 → -cr ≤ (U^k * x).re := by
  rw [all_rot (fun t => -cr ≤ t)]
  constructor
  · exact fun hx h => lower_P (preserves_P h hx)
  · intro h
    obtain ⟨j,hj,_⟩ := choose_wedge x
    apply (gf_P j x).mp
    apply Wt_sub
    apply mem_Wt.mpr
    refine ⟨hj, ?_⟩
    rw [proj_rot, neg_le]
    simpa only [gf_mul, orbit_rot _ 4 (by decide)] using h (r ((4:ℕ) : ZMod 9) * j)


theorem mem_Y (x : ℂ) :
    x ∈ Y ↔ (∀ h : H, -(2 * cr) ≤ (gf h x).re) ∧ ∃ h : H, cr ≤ (gf h x).re := by
  unfold Y
  rw [Set.mem_ofPred_eq, all_rot (fun t => -(2 * cr) ≤ t)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨r (k:ZMod 9), by rwa [orbit_rot _ _ hk]⟩
  · rintro ⟨j,h⟩
    obtain ⟨k,hk,he⟩ := orbit_re x j
    exact ⟨k,hk,he ▸ h⟩

theorem gf_Y (h : H) (x : ℂ) : gf h x ∈ Y ↔ x ∈ Y := by
  rw [mem_Y, mem_Y]
  constructor
  · rintro ⟨hlo,j,hj⟩
    refine ⟨fun i => ?_, j*h, by rwa [gf_mul]⟩
    simpa only [← gf_mul, inv_mul_cancel_right] using hlo (i*h⁻¹)
  · rintro ⟨hlo,j,hj⟩
    refine ⟨fun i => by rw [← gf_mul]; exact hlo _, j*h⁻¹, ?_⟩
    rwa [← gf_mul, inv_mul_cancel_right]

end Existence.Nine
