module

public import Poly.Basic

@[expose] public section

/-! The longest chord of the regular polygon and the diameter of its convex hull.
The side count need not be odd here. -/

noncomputable section
namespace Poly
open Hepta Set Complex

variable {n : ℕ} {x y : ℂ}

theorem root_pow_crown (hn : 0 < n) (j : ℕ) : root n ^ j ∈ crown n 1 :=
  (root_pow_n hn j).trans (one_pow _).symm

theorem frame_bounded (hn : 0 < n) : Bornology.IsBounded (frame n 1) :=
  ((crown_finite hn).isCompact_convexHull ℝ).isBounded

private theorem chord_re (hn : 0 < n) (j : ℕ) (hj : j < n) :
    (root n ^ (n / 2)).re ≤ (root n ^ j).re := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < step n := div_pos (mul_pos zero_lt_two Real.pi_pos) hn'
  have he : (n : ℝ) * step n = 2 * Real.pi := mul_div_cancel₀ _ hn'.ne'
  have hm : ((n / 2 : ℕ) : ℝ) * step n ≤ Real.pi := by
    have he' := mul_le_mul_of_nonneg_right
      (show 2 * ((n / 2 : ℕ) : ℝ) ≤ n by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)) hs.le
    linarith only [he, he']
  rw [root_pow, root_pow, cis, cis, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re]
  by_cases hh : j ≤ n / 2
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg _) hs.le) hm
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hs.le)
  rw [← Real.cos_two_pi_sub ((j : ℝ) * step n), ← he, ← sub_mul, ← Nat.cast_sub hj.le]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg _) hs.le) hm
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n - j ≤ n / 2 by omega)) hs.le)

private theorem chord_bound (hn : 0 < n) (hx : x ∈ crown n 1) (hy : y ∈ crown n 1) :
    dist x y ≤ ‖root n ^ (n / 2) - 1‖ := by
  let : NeZero n := ⟨hn.ne'⟩
  have hr : (x / y) ^ n = 1 :=
    (show (x / y) ^ n = 1 ^ n from crown_div one_ne_zero hx hy).trans (one_pow _)
  obtain ⟨j, hj, hj'⟩ := (root_primitive hn).eq_pow_of_pow_eq_one hr
  have he : x - y = (root n ^ j - 1) * y := by
    rw [hj', sub_mul, div_mul_cancel₀ _ (crown_ne hy hn one_ne_zero), one_mul]
  have hd (i : ℕ) : normSq (root n ^ i - 1) = 2 - 2 * (root n ^ i).re := by
    rw [normSq_sub, ← Complex.sq_norm, crown_unit hn norm_one (root_pow_crown hn i)]
    simp
    ring
  rw [dist_eq_norm, he, norm_mul, crown_unit hn norm_one hy, mul_one,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, hd, hd]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (chord_re hn _ hj) zero_le_two) _

/-- The diameter is attained by a vertex and the vertex half a turn away, rounded down. -/
theorem frame_diam (hn : 0 < n) :
    Metric.diam (frame n 1) = ‖root n ^ (n / 2) - 1‖ := by
  rw [frame, convexHull_diam]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (norm_nonneg _)
    (fun _ hx _ hy => chord_bound hn hx hy)) ?_
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (crown_finite hn).isBounded
    (root_pow_crown hn _) (show (1 : ℂ) ∈ crown n 1 from rfl)

theorem diam_of_corners {S : Set ℂ} (hn : 0 < n) (hs : S ⊆ frame n 1)
    (h₁ : (1 : ℂ) ∈ S) (h₂ : root n ^ (n / 2) ∈ S) :
    Metric.diam S = Metric.diam (frame n 1) := by
  refine le_antisymm (Metric.diam_mono hs (frame_bounded hn)) ?_
  rw [frame_diam hn, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem ((frame_bounded hn).subset hs) h₂ h₁

theorem far_corner_dist (hn : 0 < n) (hx : x ∈ crown n 1) :
    dist x (x * root n ^ (n / 2)) = Metric.diam (frame n 1) := by
  rw [dist_comm, dist_eq_norm, ← mul_sub_one, norm_mul, crown_unit hn norm_one hx, one_mul,
    frame_diam hn]

/-- Compact subsets of the plane realize their diameter. -/
theorem exists_diam_pair {S : Set ℂ} (hs : IsCompact S) (hu : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ S, dist x y = Metric.diam S := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := (hs.prod hs).exists_isMaxOn (hu.prod hu)
    (f := fun p : ℂ × ℂ => dist p.1 p.2) continuous_dist.continuousOn
  exact ⟨x, hx, y, hy, le_antisymm (Metric.dist_le_diam_of_mem hs.isBounded hx hy)
    (Metric.diam_le_of_forall_dist_le dist_nonneg (fun a ha b hb => hm (show (a, b) ∈ S ×ˢ S from ⟨ha, hb⟩)))⟩

theorem frame_diam_pos (hn : 1 < n) : 0 < Metric.diam (frame n 1) := by
  rw [frame_diam (by omega : 0 < n), norm_pos_iff, sub_ne_zero]
  intro h
  have hd := (root_primitive (by omega : 0 < n)).dvd_of_pow_eq_one (n / 2) h
  have := Nat.le_of_dvd (by omega : 0 < n / 2) hd
  omega

namespace Dissection
variable {k : ℕ} (D : Dissection n k)

theorem diam_part (i : Fin k) : Metric.diam (D.part i) = Metric.diam D.P :=
  (D.f i).diam_image _

theorem part_compact (hn : 0 < n) (i : Fin k) : IsCompact (D.part i) :=
  ((crown_finite hn).isCompact_convexHull ℝ).of_isClosed_subset (D.region i).closed (D.sub i)

theorem part_diam_pair (hn : 0 < n) (i : Fin k) :
    ∃ x ∈ D.part i, ∃ y ∈ D.part i, dist x y = Metric.diam D.P := by
  rw [← D.diam_part i]
  exact exists_diam_pair (D.part_compact hn i) ((D.part_thick i).mono interior_subset)

end Dissection
end Poly
