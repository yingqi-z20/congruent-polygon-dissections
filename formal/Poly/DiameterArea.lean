module

public import Poly.DiameterValue

@[expose] public section

/-! A signed endpoint valuation. The determinant gives a common value
on a directed segment, and collinear subdivision contributes zero. -/

noncomputable section
namespace Poly.Diam
open Hepta Set Complex Function
open scoped ComplexConjugate

variable {n k : ℕ} {P T : Set ℂ} {d : ℂ}

/-- A directional endpoint sum. -/
def sliceArea (d : ℂ) (P : Set ℂ) : ℂ := ev d (areaWeight d) P

/-- Sum over all unit multiples of a fixed direction. -/
def totalArea (d : ℂ) (P : Set ℂ) : ℂ :=
  ∑ᶠ y : Circle, sliceArea ((y : ℂ) * d) P

theorem sliceArea_shift (hp : Region P) (hd : d ≠ 0) (s : ℂ) :
    sliceArea d (shift s P) - sliceArea d P = ev d (wedge s) P := by
  rw [sliceArea, sliceArea, ev_shift, ← ev_sub hp hd, ← sub_eq_zero, ← ev_sub hp hd]
  apply tip_weighted_sum hp hd
  intro a b h
  rw [areaWeight_shift, areaWeight_shift, foot_same hd h]

theorem totalArea_opp (d : ℂ) (P : Set ℂ) : totalArea d (opposite P) = totalArea d P := by
  apply finsum_congr
  intro y
  simp only [sliceArea, ev_opp, areaWeight, foot_neg, wedge_neg]
  rfl

theorem totalArea_stable (hd : d ≠ 0) : Stable (totalArea d) := by
  constructor
  · intro m S A hc hp
    unfold totalArea
    rw [← finsum_sum_comm Finset.univ (fun y : Circle => fun i => sliceArea ((y : ℂ) * d) (A i))
      (fun i _ => ev_finite_angle (hp i) hd areaWeight)]
    exact finsum_congr (fun y =>
      ev_add (mul_ne_zero (Circle.coe_ne_zero y) hd) _ hc hp)
  · intro P s hp _
    unfold totalArea sliceArea
    rw [← sub_eq_zero, ← finsum_sub_distrib (ev_finite_angle (shift_region hp s) hd areaWeight)
      (ev_finite_angle hp hd areaWeight)]
    refine Eq.trans (finsum_congr ?_) (tip_weight_all hp hd (wedge s))
    exact fun y => sliceArea_shift hp (mul_ne_zero (Circle.coe_ne_zero y) hd) s

theorem moment_stable (hd : d ≠ 0) : Stable (ev d id) := by
  apply ev_stable hd
  intro s _ a b _
  simp

theorem moment_opp (d : ℂ) (P : Set ℂ) : ev d id (opposite P) = -ev d id P := by
  rw [ev_opp]
  simp only [ev, id_eq, zsmul_neg, finsum_neg_distrib]

theorem moment_frame (hn : 5 ≤ n) (ho : Odd n) (hb : Body (frame n 1)) :
    ev (root n - 1) id (frame n 1) = root n - 1 := by
  simpa only [ev, Circle.coe_one, one_mul, one_pow, ite_true, id_eq] using
    tip_frame_eval hn ho hb 1 id

theorem areaWeight_chord {a b d : ℂ} (hd : d ≠ 0) (h : b - a = d) :
    areaWeight d b - areaWeight d a = wedge a b := by
  have hp : foot d d = 0 := by simp [foot, hd]
  have hf : foot d b = foot d a := by
    rwa [← sub_eq_zero, ← foot_sub, h]
  have hw := foot_parallel d a d
  rw [hp, sub_zero, wedge_sub_left, sub_eq_zero] at hw
  rw [areaWeight, areaWeight, hf, ← wedge_sub_right, h, ← hw, ← h, wedge_sub_right,
    wedge_self, sub_zero]

theorem areaWeight_frame_edge (hn : 5 ≤ n) (u : ℂ) (hu : ‖u‖ = 1) :
    areaWeight (u * (root n - 1)) (u * root n) - areaWeight (u * (root n - 1)) u =
      root n - (root n)⁻¹ := by
  have hd : root n - 1 ≠ 0 := sub_ne_zero.mpr
    ((root_primitive (by omega : 0 < n)).ne_one (by omega))
  have hu' := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  rw [areaWeight_chord (mul_ne_zero hu' hd) (by ring)]
  have he := wedge_turn hu 1 (root n)
  rw [mul_one] at he
  rw [he, wedge, map_one, one_mul, one_mul, inv_eq_conj (show ‖root n‖ = 1 from cis_norm _)]

theorem totalArea_frame (hn : 5 ≤ n) (ho : Odd n) (hb : Body (frame n 1)) :
    totalArea (root n - 1) (frame n 1) = (2*n:ℂ) * (root n - (root n)⁻¹) := by
  classical
  rw [← angular_constant ho.pos ho]
  apply finsum_congr
  intro y
  unfold sliceArea ev
  rw [tip_frame_eval hn ho hb]
  by_cases hy : (y : ℂ)^n = 1
  · rw [ite_eq_left hy, ite_eq_left (Or.inl hy)]
    exact areaWeight_frame_edge hn _ (Circle.norm_coe y)
  by_cases hneg : (-(y : ℂ))^n = 1
  · rw [ite_eq_right hy, ite_eq_left hneg, ite_eq_left (Or.inr hneg)]
    have h := areaWeight_frame_edge hn (-(y : ℂ)) ((norm_neg _).trans (Circle.norm_coe _))
    simpa only [areaWeight, neg_mul, foot_neg_dir] using h
  simp only [hy, hneg, or_self, ite_false]

end Poly.Diam
