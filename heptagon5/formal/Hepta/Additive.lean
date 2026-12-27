module

public import Hepta.Layout

@[expose] public section
noncomputable section
namespace Hepta
open Set Complex Filter
variable {α : Type*} [Fintype α] {T : Set ℂ}

/-- At a generic side probe, an interior-disjoint finite family has at
most one owner. The order of the two one-sided limits is built into probe. -/
theorem sum_bit (P : α → Set ℂ) (hp : ∀ i, Region (P i))
    (ha : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (hc : (⋃ i, P i) = T) (z : ℂ) {d e : ℂ} (he : (e/d).im ≠ 0) :
    ∑ i, bit (Touch (P i) z d e) = bit (Touch T z d e) := by
  classical
  have H : Touch T z d e ↔ ∃ i, Touch (P i) z d e := by
    simp only [← hc, Touch, mem_iUnion, frequently_exists]
  by_cases ht : Touch T z d e
  · obtain ⟨i, hi⟩ := H.mp ht
    rw [bit_true ht, Finset.sum_eq_single i, bit_true hi]
    · intro j _ hji
      apply bit_false
      intro hj
      obtain ⟨x,hx,hy⟩ := (((hp j).inside he hj).and ((hp i).inside he hi)).exists
      exact disjoint_left.mp (ha hji) hx hy
    · simp
  · rw [bit_false ht]
    exact Finset.sum_eq_zero fun j _ => bit_false fun hj => ht (H.mpr ⟨j,hj⟩)

theorem sum_tip (P : α → Set ℂ) (hp : ∀ i, Region (P i))
    (ha : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j)))
    (hc : (⋃ i, P i) = T) (z : ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∑ i, tip (P i) z d = tip T z d := by
  have hj (v : ℂ) (hv : v ≠ 0) : ∑ i, jump (P i) z v = jump T z v := by
    unfold jump
    rw [Finset.sum_sub_distrib, sum_bit P hp ha hc z (left_ne hv),
        sum_bit P hp ha hc z (right_ne hv)]
  unfold tip
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hj d hd, hj (-d) (neg_ne_zero.mpr hd)]

theorem Layout.sum_tip_image {n : ℕ} (L : Layout n) (g : Iso) (z : ℂ) {d : ℂ}
    (hd : d ≠ 0) :
    ∑ i, tip (g '' L.part i) z d = tip (g '' frame n 1) z d := by
  apply sum_tip (fun i => g '' L.part i) (fun i => (L.region i).image g) _ _ z hd
  · intro i j h
    rw [← iso_int, ← iso_int, disjoint_image_iff g.injective]
    exact L.apart h
  · rw [← image_iUnion, show (⋃ i, L.part i) = frame n 1 from L.cover]
end Hepta
