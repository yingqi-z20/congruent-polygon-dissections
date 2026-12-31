module

public import Poly.DiameterCorrection

@[expose] public section

/-! The odd-polygon diameter obstruction. The corrected summand repeats
on each orbit of the 2n oriented directions. The finite angular sum
therefore permits the required division before denominator cancellation. -/

noncomputable section
namespace Poly
open Hepta Set Complex Function Common Denom
open scoped ComplexConjugate

namespace Diam
variable {n k : ℕ} {P : Set ℂ} {d : ℂ}

namespace Reps
variable (R : Reps n)

theorem adjusted_turn (hn : 0 < n) {u : Circle} (hu : (u : ℂ)^n = 1) (d : ℂ) (P : Set ℂ) :
    ev ((u:ℂ)*d) (R.adjusted ((u:ℂ)*d)) (turn u P) = ev d (R.adjusted d) P := by
  rw [ev_turn]
  have he (z : ℂ) : R.adjusted ((u:ℂ)*d) (u*z) = R.adjusted d z := by
    rw [adjusted, adjusted, R.correction_turn hn hu, areaWeight, areaWeight,
      foot_turn (Circle.coe_ne_zero u), wedge_turn (Circle.norm_coe u)]
  simp only [he]

theorem avg_turn (hn : 0 < n) {u : Circle} (hu : (u : ℂ)^n = 1) (d : ℂ) (P : Set ℂ) :
    avg n (ev ((u:ℂ)*d) (R.adjusted ((u:ℂ)*d))) P = avg n (ev d (R.adjusted d)) P := by
  let g := (rotation u).toIsometryEquiv
  have hg₀ : g 0 = 0 := mul_zero (u:ℂ)
  have hg₁ : g 1 ∈ crown n 1 := by
    change ((u:ℂ)*1)^n = 1^n
    rw [mul_one, hu, one_pow]
  obtain ⟨e, he⟩ := sym_perm hn g hg₀
    (crown_motion hn g hg₀ (show (1 : ℂ) ∈ crown n 1 from rfl) hg₁)
  symm
  apply Fintype.sum_equiv e
  intro a
  rw [he]
  have him : (sym n a).trans g '' P = turn u (sym n a '' P) := by
    rw [turn, image_image]
    rfl
  rw [him, R.adjusted_turn hn hu]

theorem avg_neg (d : ℂ) (P : Set ℂ) :
    avg n (ev (-d) (R.adjusted (-d))) P = avg n (ev d (R.adjusted d)) P := by
  have h : R.adjusted (-d) = R.adjusted d := by
    funext z
    simp only [adjusted, areaWeight, foot_neg_dir]
  simp only [h, avg, ev_neg_dir]

theorem avg_finite (hp : Region P) (hd : d ≠ 0) :
    HasFiniteSupport (fun y : Circle => avg n (ev ((y:ℂ)*d) (R.adjusted ((y:ℂ)*d))) P) := by
  apply (finite_iUnion fun a : Bool × Fin n =>
    ev_finite_angle (hp.image (sym n a)) hd R.adjusted).subset
  intro y hy
  by_contra h
  apply hy
  apply Finset.sum_eq_zero
  intro a _
  exact by_contra fun he => h (mem_iUnion.mpr ⟨a, he⟩)

theorem avg_total (hp : Region P) (hd : d ≠ 0) :
    (∑ᶠ y : Circle, avg n (ev ((y:ℂ)*d) (R.adjusted ((y:ℂ)*d))) P) =
      avg n (totalArea d) P := by
  unfold avg
  rw [finsum_sum_comm Finset.univ (fun y : Circle => fun a =>
    ev ((y:ℂ)*d) (R.adjusted ((y:ℂ)*d)) (sym n a '' P))
    (fun a _ => ev_finite_angle (hp.image _) hd R.adjusted)]
  apply Finset.sum_congr rfl
  exact fun a _ => R.adjusted_total hd (hp.image _)

end Reps

/-- The divisibility obstruction holds more generally for any dissection
whose linear parts belong to the dihedral group or its negative, with
algebraic-integer translations in one common coordinate system. -/
theorem Table.dvd (S : Table n k) (hn : 5 ≤ n) (ho : Odd n) : k ∣ 2 * n := by
  obtain ⟨R⟩ := reps_exist ho
  have hd : root n - 1 ≠ 0 := sub_ne_zero.mpr ((root_primitive ho.pos).ne_one (by omega))
  apply Denom.dvd hn ho (root_primitive ho.pos) S.kpos
  rw [← S.area_eq hn ho, ← R.avg_total S.shape hd]
  change _ ∈ budget n
  apply angular_divide ho.pos ho _ _ (R.avg_finite S.shape hd) _ _ (R.adjusted_avg S hn ho)
  · intro y
    rw [Circle.coe_neg, neg_mul, R.avg_neg]
  · intro u hu y
    rw [Circle.coe_mul, mul_assoc, R.avg_turn ho.pos hu]

end Diam

namespace Dissection
variable {n k : ℕ} (D : Dissection n k)

/-- Necessity in the diameter classification. This includes all finite
polygonal unions and isometries, including orientation-reversing ones. -/
theorem diameter_dvd (hn : 5 ≤ n) (ho : Odd n)
    (hd : Metric.diam D.P = Metric.diam (frame n 1)) : k ∣ 2 * n := by
  obtain ⟨S⟩ := Diam.table_of_diameter D (by omega) hd
  exact S.dvd hn ho

theorem diameter_part_dvd (hn : 5 ≤ n) (ho : Odd n) (i : Fin k)
    (hd : Metric.diam (D.part i) = Metric.diam (frame n 1)) : k ∣ 2 * n := by
  rw [D.diam_part] at hd
  exact D.diameter_dvd hn ho hd

theorem diameter_loss (hn : 5 ≤ n) (ho : Odd n) (hk : ¬ k ∣ 2*n) (i : Fin k) :
    Metric.diam (D.part i) < Metric.diam (frame n 1) :=
  lt_of_le_of_ne (Metric.diam_mono (D.sub i) (frame_bounded ho.pos))
    (fun h => hk (D.diameter_part_dvd hn ho i h))

end Dissection
end Poly
