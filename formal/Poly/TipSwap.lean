module

public import Poly.Tip

@[expose] public section

/-! Angular cancellation after applying a weight to each endpoint. -/

noncomputable section
namespace Poly
open Hepta Set Complex Function

/-- The weight may be arbitrary. All sums reduce to finite sums over the
directions with a nonzero tip and the finitely many endpoints on each. -/
theorem tip_weight_all {P : Set ℂ} (hp : Region P) {d : ℂ} (hd : d ≠ 0) (w : ℂ → ℂ) :
    (∑ᶠ y : Circle, ∑ᶠ z : ℂ, tip P z ((y:ℂ)*d) • w z) = 0 := by
  classical
  let f := fun (y : Circle) (z : ℂ) => tip P z ((y:ℂ)*d)
  have hf : (support f).Finite := tip_finite_angle hp hd
  let S := hf.toFinset
  have hzero (y : Circle) (hy : y ∉ S) (z : ℂ) : f y z = 0 := by
    have h : f y = 0 := by_contra fun h' => hy (hf.mem_toFinset.mpr h')
    rw [h]
    rfl
  have hs : support (fun y => ∑ᶠ z, f y z • w z) ⊆ S := by
    intro y hy
    exact by_contra fun hn => hy (by simp only [hzero y hn,zero_smul,finsum_zero])
  have hc (z : ℂ) : ∑ y ∈ S, f y z = 0 := by
    have h : support (fun y => f y z) ⊆ S := fun y hy =>
      by_contra fun hn => hy (hzero y hn z)
    rw [← finsum_eq_sum_of_support_subset _ h]
    exact tip_angular hp hd z
  change (∑ᶠ y : Circle, ∑ᶠ z : ℂ, f y z • w z) = 0
  rw [finsum_eq_sum_of_support_subset _ hs,
    sum_finsum_comm S (fun y z => f y z • w z)
      (fun y _ => (hp.finite_tip (mul_ne_zero (Circle.coe_ne_zero y) hd)).smul_left w)]
  simp only [← Finset.sum_smul,hc,zero_smul,finsum_zero]

end Poly
